import ExactCVP.ReleaseKernelRAMClean

/-! # Charged execution in an arbitrary caller with actual prefix guarantees -/

namespace CVPRelease.KernelRAM

open LinftySVP.Algorithm (Memory bits Program State run step Instr instructionCost
  run_add run_one run_support_extend)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun)

variable {B : Program} {t v w y : State} {a j k : ℕ} {i : Instr}

open LinftySVP.Algorithm (addressBits WellFormed peak_le_initial_plus_twice_elapsed)
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (Stored addr)
open GDD.External.GFH (Residues)

variable {W : Window} {L p q n P : ℕ} {z : Residues n P}

/-- Polynomial price as a function of dimension, modulus bit count and
the number of bits for the caller's address limit. -/
def bitTime (n b A : ℕ) :=
  let d := width b + A + 2 + 1
  (1 + 3*A + d*d) * ticks n b

def sized (W : Window) (b : ℕ) : Window := {W with width := width b}

theorem bitTime_eq (W : Window) (L n b : ℕ) :
    (sized W b).unit L * ticks n b = bitTime n b (addressBits (max W.hi L)) := by
  rw [MatVec.price_eq, pow_two]
  rfl

theorem window_width (W : Window) (L b : ℕ) :
    ((sized W b).env L).width = 3*b + 2 + addressBits (max W.hi L) + 2 := rfl

theorem operands_cost {m : Memory} {x : ℤ} (op : Instr) (hx : x ∈ operands m op) :
    bits x ≤ instructionCost m op := by
  by_cases h : ∃ a ∈ readCells m op, m a = x
  · obtain ⟨a,ha,rfl⟩ := h
    exact read_cost ha
  · cases op <;> simp [operands, readCells] at hx h
    all_goals first | tauto | (subst x; exact Nat.le_add_left ..)

theorem operands_bound {last : State} {cap : ℕ} (path : run B k t = PMF.pure last)
    (live : last.halted = false) (price : last.time ≤ t.time + cap)
    (hj : j < k) (hv : v ∈ (run B j t).support) (fetch : B[v.pc]? = some i) :
    ∀ x ∈ operands v.mem i, bits x ≤ cap := by
  obtain ⟨u,hu⟩ := (step B v).support_nonempty
  have mid : u ∈ (run B (j+1) t).support := by
    rw [run_add,PMF.mem_support_bind_iff]
    exact ⟨v,hv,by rw [run_one]; exact hu⟩
  obtain ⟨r, hr, tail⟩ := run_support_extend B t u hj mid
  rw [path, PMF.mem_support_pure_iff] at hr
  subst r
  have charged := step_charge (MatVec.live_prefix path live hj.le hv) fetch hu
  have := elapsed tail
  have := elapsed hv
  exact fun _ hx => (operands_cost i hx).trans (by omega)

/-- All fields refer to the same actual return tick k. In particular the
write set excludes the destination on rejection, including earlier prefixes. -/
structure Returned (W : Window) (L : ℕ) (B : Program) (t v : State)
    (p q : ℕ) (z : Residues n P) (k : ℕ) : Prop where
  pc : v.pc = t.pc + 97
  live : v.halted = false
  budget : k ≤ ticks n P.size
  span : Span W L B t v k
  execution : run B k t = PMF.pure v
  charged : v.time ≤ t.time + W.unit L * k
  peak : WellFormed t → v.peak ≤ t.peak + 2 * (v.time - t.time)
  output : Output q (change z) v.mem
  exactMatrix : ∀ {m : ℕ} (A : Spec.Basis m n),
    readChange n q v.mem = (Rect.prepare A z).map Prod.fst
  flag : ∀ {m : ℕ} (A : Spec.Basis m n), v.mem 227 = if (Rect.prepare A z).isSome then 1 else 0
  stored : ∀ D, change z = some D → WordsAt v.mem q (zm D) ∧
    ∀ i r : Fin n, bits (v.mem (addr q n i.val r.val)) ≤ P.size
  pre : WritePrefix B t k (footprint q (change z))
  frame : ∀ j ≤ k, ∀ w ∈ (run B j t).support, SameOutside (footprint q (change z)) t.mem w.mem
  preserved : ∀ j ≤ k, ∀ w ∈ (run B j t).support, Input p q z w.mem ∧
    (∀ a, 200 ≤ a → a < 256 → a ≠ 227 → w.mem a = t.mem a)
  reads : Clean B t k p n
  rejected : change z = none → RejectAccess B t k p q n

/-- Arbitrary placement, arbitrary initial clock and arbitrary scratch. -/
theorem placed [NeZero P] (l : Layout W p q n) (h : Input p q z t.mem)
    (hw : width P.size ≤ W.width) (live : t.halted = false)
    (atCode : At B t.pc (program t.pc)) (limit : t.pc + 97 ≤ L) :
    ∃ v k, Returned W L B t v p q z k := by
  obtain ⟨u,k,path,rate,out,fr,pre⟩ := machine l h hw
  have actual : ExactRun W code t.mem u k (footprint q (change z)) := ⟨path,fr,pre⟩
  obtain ⟨v,pc,on,post,span,time,writesOnly,frame⟩ :=
    actual.placed (post := Output q (change z)) out B t rfl live atCode L (by rwa [code_size])
  have reads := clean l h hw actual live atCode
  refine ⟨v,k,by rwa [code_size] at pc,on,rate,span,span.run,time,?_,post,?_,?_,?_,
    writesOnly,frame,?_,reads,?_⟩
  · exact fun well => peak_le_initial_plus_twice_elapsed B k t v well
      (by rw [span.run, PMF.mem_support_pure_iff])
  · intro m A
    rw [prepare_projection]
    exact post.read
  · intro m A
    have flag := post.flag
    rwa [← prepare_projection A, Option.isSome_map] at flag
  · intro D eq
    have data : Output q (some D) v.mem := eq ▸ post
    refine ⟨data.words, fun i r => ?_⟩
    rw [data.2 i r]
    exact accepted_bits eq i r
  · intro j hj w hw'
    have keep := (frame j hj w hw').mono (footprint_sub ..)
    exact ⟨h.keep l keep, (l.preserved keep).1⟩
  · intro reject
    rw [reject] at writesOnly
    exact reads.reject l writesOnly span.run on

/-- The window's address range determines the address charge. The program
needs only the stated linear payload width, regardless of other memory. -/
theorem placed_polynomial [NeZero P] (l : Layout W p q n) (h : Input p q z t.mem)
    (live : t.halted = false) (atCode : At B t.pc (program t.pc)) (limit : t.pc + 97 ≤ L) :
    ∃ v k, Returned (sized W P.size) L B t v p q z k ∧
      v.time ≤ t.time + bitTime n P.size (addressBits (max W.hi L)) ∧
      ∀ j < k, ∀ w ∈ (run B j t).support, ∀ op, B[w.pc]? = some op →
        ∀ x ∈ operands w.mem op, bits x ≤ bitTime n P.size (addressBits (max W.hi L)) := by
  have l' : Layout (sized W P.size) p q n :=
    ⟨l.srcHigh,l.dstHigh,l.srcEnd,l.dstEnd,l.free⟩
  obtain ⟨v,k,ret⟩ := placed l' h le_rfl live atCode limit
  have cap := ret.charged.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ret.budget) _)
  rw [bitTime_eq] at cap
  exact ⟨v,k,ret,cap,fun _ hj _ hv _ fetch => operands_bound ret.execution ret.live cap hj hv fetch⟩

#print axioms bitTime
#print axioms sized
#print axioms placed
#print axioms placed_polynomial

end CVPRelease.KernelRAM

