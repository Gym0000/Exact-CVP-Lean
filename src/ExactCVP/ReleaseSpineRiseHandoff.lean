import ExactCVP.ReleaseSpineRiseInterface

/-! # Starting at the actual result of the descending RAM driver -/

namespace CVPRelease.SpineRise

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open PickScan (Fraction power)
open Spine (Frame plan)
open SpineRAM (top record actual Stored)
variable {n b i j d lo hi : ℕ} {u v w : Memory} {p q : Fraction} {W : Window}
  {sq : Fin n → ℚ} {s : ℚ} {f g : Frame n} {fs : List (Frame n)}
variable {k L T : ℕ} {entry z e : State} {P : Program} {x : Text}
open CVPBase (gsLengthSq)
open GramCore (Data Column)
open GramRebase (cache)
open Spec (Basis)
open LevelReuse (Cache)
open WindowStep (Input inputBits)

variable {m a : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {C : Cache n} {mid : State}

/-- The field allowance is a function of original widths only. -/
def fieldBudget (C : Cache n) (p : Fraction) := SpineRAM.fieldBound n (inputBits C p)

/-- A stored plan can be supplied independently of the descent code.
The data bound on the original lengths follows from the cache equations
for a represented full-column-rank basis. -/
theorem from_stored (hn : 0 < n) (high : 257 ≤ d)
    (val : (p.num : ℚ) / p.den = s) (tr : Spine.Trace sq n (plan sq s n))
    (lengths : ∀ r, Spine.Fits (3*inputBits C p) (sq r))
    (rows : Stored entry.mem d p (plan sq s n))
    (rank : entry.mem 205 = (n : ℤ))
    (ptr : entry.mem 217 = (top d (plan sq s n).length : ℤ))
    (count : entry.mem 218 = ((plan sq s n).length : ℤ)) (live : entry.halted = false) :
    let fs := plan sq s n
    ∃ z, Ready d p fs 0 z.mem ∧ ∀ P, At P entry.pc (loopProgram entry.pc) →
      ∀ L, entry.pc+75 ≤ L → Chain d (fieldBudget C p) sq p fs fs.length P entry z L :=
  consume (schedule C hn val tr lengths) high le_rfl ⟨⟨rank,ptr,count⟩,rows⟩ live

theorem from_output (hn : 0 < n) (high : 257 ≤ d)
    (val : (p.num : ℚ) / p.den = s) (tr : Spine.Trace sq n (plan sq s n))
    (lengths : ∀ r, Spine.Fits (3*inputBits C p) (sq r))
    (out : SpineRAM.Output a d sq s C p entry.mem) (live : entry.halted = false) :
    let fs := plan sq s n
    ∃ z, Ready d p fs 0 z.mem ∧ ∀ P, At P entry.pc (loopProgram entry.pc) →
      ∀ L, entry.pc+75 ≤ L → Chain d (fieldBudget C p) sq p fs fs.length P entry z L :=
  from_stored hn high val tr lengths out.rows out.rank out.cursor out.count live

theorem from_basis (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (high : 257 ≤ d) (pos : 0 < s) (val : (p.num : ℚ) / p.den = s)
    (out : SpineRAM.Output a d (gsLengthSq A) s (cache D X y) p entry.mem)
    (live : entry.halted = false) :
    let fs := plan (gsLengthSq A) s n
    ∃ z, Ready d p fs 0 z.mem ∧ ∀ P, At P entry.pc (loopProgram entry.pc) →
      ∀ L, entry.pc+75 ≤ L →
        Chain d (fieldBudget (cache D X y) p) (gsLengthSq A) p fs fs.length P entry z L :=
  from_output hn high val (Spine.plan_trace le_rfl (CVPBase.gsLengthSq_nonneg A) pos)
    (NextNorm.seed_lengths rep full p) out live

/-- For a physical descent the price witnesses of the actual calls
already bound all stored pairs. No additional width or Gram hypothesis
is needed at this interface. -/
theorem descent_schedule (hn : 0 < n) (down : SpineRAM.Placed a d sq s C p P entry mid L) :
    Schedule sq p (plan sq s n) (fieldBudget C p) := by
  refine ⟨hn,down.proof.chain,by rw [down.value]; exact Spine.head_plan ..,
    (Spine.length_plan ..).2,?_⟩
  intro j hj
  obtain ⟨_,_,_,_,visit,_⟩ := down.timeline.calls j hj
  have bound := visit.legal.width.trans (SpineRAM.fields_le C p)
  simp only [inputBits, max_le_iff] at bound
  exact ⟨bound.2.2.1,bound.2.2.2⟩

theorem from_placed (hn : 0 < n) (down : SpineRAM.Placed a d sq s C p P entry mid L) :
    let fs := plan sq s n
    ∃ z, Ready d p fs 0 z.mem ∧ ∀ Q, At Q mid.pc (loopProgram mid.pc) →
      ∀ limit, mid.pc+75 ≤ limit →
        Chain d (fieldBudget C p) sq p fs fs.length Q mid z limit :=
  consume (descent_schedule hn down) down.layout.dest le_rfl
    (ready_of_output down.proof.output) down.awake

/-- The entry for a caller interested in a single returning descriptor,
before adding a back edge or running any client code. -/
theorem read_one (h : Schedule sq p fs b) (high : 257 ≤ d)
    (hj : j < fs.length) (rd : Ready d p fs (j+1) entry.mem)
    (live : entry.halted = false) (here : At P entry.pc (program entry.pc)) :
    let k := ticks fs j
    let A := address d n (entry.pc+70)
    Runs (window d n b) text entry.mem k writes (Result d p fs j hj) ∧
    PrefixIn text entry.mem k writes ∧
    ∃ z, Visit d b p fs j hj P entry z (entry.pc+70) ∧
      run P k entry = PMF.pure z ∧ z.pc = entry.pc+70 ∧ z.halted = false ∧
      SameOutside writes entry.mem z.mem ∧ Result d p fs j hj z.mem ∧
      z.mem 217 = entry.mem 217 - 6 ∧ z.mem 218 = entry.mem 218 - 1 ∧
      z.mem 176 = entry.mem 205 - z.mem 170 ∧
      k ≤ stepBound n ∧ z.time ≤ entry.time + timeBound n b A (stepBound n) ∧
      SpineRAM.Metered P entry z k A (wordBound n b A) writes ∧
      (∀ t ≤ k, ∀ e ∈ (run P t entry).support, Prefix d n b (entry.pc+70) entry z e) ∧
      (∀ a, 170 ≤ a → a ≤ 179 → bits (z.mem a) ≤ wordBound n b A) ∧
      ∀ t < k, ∀ e ∈ (run P t entry).support, ∀ dst src, P[e.pc]? = some (.load dst src) →
        (d : ℤ) ≤ e.mem src ∧ e.mem src < entry.mem 217 := by
  intro k A
  obtain ⟨z,r,go⟩ := placed h high hj rd live
  have visit := go P here _ le_rfl
  have e := visit.placed
  refine ⟨visit.one.runs,e.exec.pre,z,visit,e.exec.span.run,e.exec.pc,e.exec.live,e.exec.frame,
    r,?_,?_,?_,e.exec.count,e.time,e.prices,fun _ ht _ he => e.resources ht he,
    fun a l u => r.published h _ a (.inl ⟨l,u⟩),?_⟩
  · rw [rd.ptr,r.loaded.ptr,SpineRAM.top_succ]; omega
  · rw [rd.count,r.loaded.count]; omega
  · rw [rd.rank,r.loaded.start,r.loaded.cols,Frame.cols,Nat.cast_sub (h.ctx hj).bounded]
  · intro t lt state hs dst src get
    obtain ⟨l,u,_⟩ := e.load lt hs get
    have left : d ≤ lower d j := by unfold lower top; split <;> omega
    rw [rd.ptr]; omega

#print axioms from_stored
#print axioms from_output
#print axioms from_basis
#print axioms descent_schedule
#print axioms from_placed
#print axioms read_one

end CVPRelease.SpineRise
