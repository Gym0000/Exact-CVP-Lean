import ExactCVP.ReleaseKernelRAMAccess

/-!
# Uniform time implies absence of uninitialized reads

Replace one unrestricted initial word with a number wider than the entire
time allowance. Its first read would already cost more than the allowance.
This comparison is made at each supported prefix, including the case that
the two executions have different total step counts.
-/

namespace CVPRelease.KernelRAM

open LinftySVP.Algorithm (Memory bits Program State run step Instr instructionCost
  run_add run_one run_support_extend)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun)

variable {B : Program} {t v w y : State} {a j k : ℕ} {i : Instr}

variable {W : Window} {b : Text} {u : Memory} {E : Finset ℕ}

/-- Truncating the caller after the fragment shows that no supported
strict prefix has already reached the return address. -/
theorem before_return (path : ExactRun W b t.mem u k E) (live : t.halted = false)
    (placed : At B t.pc (fragment ctl (lowered b) t.pc))
    (hj : j < k) (hv : v ∈ (run B j t).support) :
    v.pc < t.pc + (lowered b).size := by
  let lim := t.pc + (lowered b).size
  let T := B.take lim
  have copy : At T t.pc (fragment ctl (lowered b) t.pc) := by
    intro d hd
    have inside : t.pc + d < lim := by
      rw [LinftySVP.Algorithm.Structured.fragment_length] at hd
      exact Nat.add_lt_add_left hd _
    simpa [T,inside] using placed d hd
  have bounded (l : ℕ) (hl : l < k) (y : State) (hy : y ∈ (run T l t).support) : y.pc < lim := by
    obtain ⟨op,_,f⟩ := MatVec.fetch_local path rfl live copy l hl y hy
    by_contra! ge
    rw [List.getElem?_eq_none (by simp [T]; omega)] at f
    contradiction
  have shadow : v ∈ (run T j t).support := by
    induction j generalizing v with
    | zero => exact hv
    | succ j ih =>
      rw [run_add, PMF.mem_support_bind_iff] at hv ⊢
      obtain ⟨r,hr,hv⟩ := hv
      have hr' := ih (by omega) hr
      have eq : T[r.pc]? = B[r.pc]? := by
        simp [T, bounded j (by omega) r hr']
      refine ⟨r,hr',?_⟩
      rw [run_one] at hv ⊢
      simpa only [step, FasterSVP.RAM.step, eq] using hv
  exact bounded j hj v shadow

/-- A physical write at some strictly earlier tick. -/
def WrittenBefore (B : Program) (t : State) (j a : ℕ) : Prop :=
  ∃ l < j, ∃ y ∈ (run B l t).support, y.halted = false ∧
    ∃ op, B[y.pc]? = some op ∧ writeTarget y.mem op = some a

theorem Diff.read {x : ℤ} (d : Diff a x v w) (read : a ∈ readCells v.mem i) :
    a ∈ readCells w.mem i := by
  cases i <;> simp [readCells, d.mem, Finsupp.update_apply] at read ⊢ <;> grind

/-- The comparison run may have a different time, peak and length. At
the current tick we need only that its return address is the same. -/
theorem no_read_before_write {x : ℤ} {t' last : State} {length : ℕ}
    (path : ExactRun W b t.mem u k E) (live : t.halted = false)
    (placed : At B t.pc (fragment ctl (lowered b) t.pc))
    (start : Diff a x t t') (alt : run B length t' = PMF.pure last)
    (pc : last.pc = t.pc + (lowered b).size) (large : last.time < bits x)
    (hj : j < k) (hv : v ∈ (run B j t).support) (fresh : ¬ WrittenBefore B t j a) :
    (∃ w ∈ (run B j t').support, Diff a x v w ∧ j < length) ∧
      ∀ op, B[v.pc]? = some op → a ∉ readCells v.mem op := by
  obtain ⟨z,_,_,on,spans⟩ := path.steps t rfl
  have active {l : ℕ} {r : State} (hl : l ≤ k) (hr : r ∈ (run B l t).support) :=
    MatVec.live_prefix (spans B live placed _ le_rfl).run (on live) hl hr
  have finish (l : ℕ) (hl : l < k) (r : State) (hr : r ∈ (run B l t).support)
      (paired : ∃ w ∈ (run B l t').support, Diff a x r w ∧ l ≤ length) :
      (∃ w ∈ (run B l t').support, Diff a x r w ∧ l < length) ∧
      ∀ op, B[r.pc]? = some op → a ∉ readCells r.mem op := by
    obtain ⟨w,hw,d,le⟩ := paired
    have early : l < length := by
      rcases le.eq_or_lt with eq | lt
      · subst l
        rw [alt, PMF.mem_support_pure_iff] at hw
        have bound := before_return path live placed hl hr
        rw [← d.pc,hw,pc] at bound
        exact False.elim (lt_irrefl _ bound)
      · exact lt
    refine ⟨⟨w,hw,d,early⟩, ?_⟩
    intro op fetch read
    have price := operand_le_finish alt early hw (d.halted.trans (active hl.le hr))
      (show B[w.pc]? = some op by rw [d.pc, fetch]) (d.read read)
    simp [d.mem] at price
    exact (not_le_of_gt large) price
  induction j generalizing v with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hv
    exact finish _ hj v hv ⟨t', (PMF.mem_support_pure_iff _ _).mpr rfl, start, Nat.zero_le _⟩
  | succ j ih =>
    refine finish _ hj v hv ?_
    rw [run_add, PMF.mem_support_bind_iff] at hv
    obtain ⟨r,hr,hv⟩ := hv
    have prior : ¬ WrittenBefore B t j a := by
      rintro ⟨l,hl,h⟩
      exact fresh ⟨l,by omega,h⟩
    obtain ⟨⟨w,hw,d,early⟩,nr⟩ := ih (by omega) hr prior
    have onR := active (by omega) hr
    obtain ⟨op,_,f⟩ := MatVec.fetch_local path rfl live placed j (by omega) r hr
    have nw : writeTarget r.mem op ≠ some a :=
      fun hit => fresh ⟨j,by omega,r,hr,onR,op,f,hit⟩
    rw [run_one] at hv
    obtain ⟨y,hy,d'⟩ := d.step onR f (nr op f) nw hv
    refine ⟨y,?_,d',early⟩
    rw [run_add, PMF.mem_support_bind_iff]
    exact ⟨w,hw,by rw [run_one]; exact hy⟩



open GDD.External.GFH (Residues)

variable {p q n P : ℕ} {z : Residues n P}

/-- Addresses whose contents are specified by the input ABI. -/
def initialized (p n : ℕ) (a : ℕ) : Prop :=
  a = 210 ∨ a = 221 ∨ a = 225 ∨ a = 226 ∨ a ∈ rg p n

theorem Input.replace {s : Memory} (h : Input p q z s) (free : ¬initialized p n a) (x : ℤ) :
    Input p q z (s.update a x) := by
  rw [initialized, mem_rg] at free
  constructor
  · simpa [Finsupp.update_apply, show 210 ≠ a by omega] using h.rank
  · simpa [Finsupp.update_apply, show 221 ≠ a by omega] using h.modulus
  · simpa [Finsupp.update_apply, show 225 ≠ a by omega] using h.source
  · simpa [Finsupp.update_apply, show 226 ≠ a by omega] using h.dest
  · intro r
    simpa [Finsupp.update_apply, show p+r.val ≠ a by omega] using h.data r

/-- This quantifies over reads of scratch, indirect data, test registers and
the flag. The current instruction's own write does not count as initialization. -/
def Clean (B : Program) (t : State) (k p n : ℕ) : Prop :=
  ∀ j < k, ∀ v ∈ (run B j t).support, ∀ i, B[v.pc]? = some i →
    ∀ a ∈ readCells v.mem i, initialized p n a ∨ WrittenBefore B t j a

theorem clean [NeZero P] (l : Layout W p q n) (h : Input p q z t.mem)
    (hw : width P.size ≤ W.width) (path : ExactRun W code t.mem u k E)
    (live : t.halted = false) (placed : At B t.pc (program t.pc)) : Clean B t k p n := by
  intro j hj v hv op fetch a read
  by_contra! bad
  let L := t.pc + (lowered code).size
  let cap := t.time + W.unit L * ticks n P.size
  let x : ℤ := ((2^cap : ℕ) : ℤ)
  let t' : State := { t with mem := t.mem.update a x }
  obtain ⟨_,len,steps,rate,_⟩ := machine l (h.replace bad.1 x) hw
  obtain ⟨last,_,pc,_,spans⟩ := steps t' rfl
  have span := spans B live placed L le_rfl
  have time : last.time ≤ cap :=
    span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ rate) _)
  have big : cap < bits x := by
    change cap < (2^cap : ℕ).size
    exact lt_of_not_ge (fun e => (lt_irrefl _) (Nat.size_le.mp e))
  have start : Diff a x t t' := ⟨rfl,rfl,rfl⟩
  exact (no_read_before_write path live placed start span.run pc (time.trans_lt big)
    hj hv bad.2).2 op fetch read

/-- Every address touched on rejection is either in the register bank,
the control slot or the resident input vector. -/
def RejectAccess (B : Program) (t : State) (k p q n : ℕ) : Prop :=
  ∀ j < k, ∀ v ∈ (run B j t).support, ∀ i, B[v.pc]? = some i →
    ∀ a ∈ memoryAddresses v.mem i, (a ≤ 256 ∨ a ∈ rg p n) ∧ a ∉ rg q (n*n)

theorem Clean.reject (l : Layout W p q n) (h : Clean B t k p n)
    (pre : WritePrefix B t k scratch) {last : State} (path : run B k t = PMF.pure last)
    (live : last.halted = false) : RejectAccess B t k p q n := by
  intro j hj v hv op fetch a hit
  have low (inScratch : a ∈ scratch) : a ≤ 256 := by
    rw [mem_scratch] at inScratch
    omega
  have location : a ≤ 256 ∨ a ∈ rg p n := by
    rcases read_or_write hit with read | wr
    · rcases h j hj v hv op fetch a read with init | ⟨b,hb,w,hw,ok,o,f,e⟩
      · rw [initialized, mem_rg] at init
        rw [mem_rg]
        omega
      · exact .inl (low (pre b (hb.trans hj) w hw ok o f a e))
    · exact .inl (low (pre j hj v hv (MatVec.live_prefix path live hj.le hv) op fetch a wr))
  refine ⟨location, ?_⟩
  rcases location with small | src
  · have := l.dstHigh
    rw [mem_rg]
    omega
  · exact Finset.disjoint_left.mp l.free src

#print axioms no_read_before_write
#print axioms clean
#print axioms Clean.reject

end CVPRelease.KernelRAM
