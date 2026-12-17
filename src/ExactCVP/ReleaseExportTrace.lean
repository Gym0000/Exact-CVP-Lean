import ExactCVP.ReleaseLink
import ExactCVP.ReleaseClear
import ExactCVP.ReleaseAddress

/-!
# Charged blocks and physical address traces

The trace records every occurrence in the guest bank, including indirect
addresses, in execution order. It is derived from the fetched instructions
and their own pre-step memories. It counts both reads and writes.
-/

namespace CVPRelease.Export

open Guest
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {P : Program} {s t u : State} {F k j c b pc : ℕ}
  {E D : Finset ℕ} {xs ys : List ℕ} {m : Memory} {ops : Ops}

/-- The part of one instruction's memory footprint in the guest bank. -/
def high (F : ℕ) (m : Memory) (i : Instr) : List ℕ :=
  (memoryAddresses m i).filter (fun a => decide (F ≤ a))

/-- A concrete trace along a deterministic interval of the ambient program. -/
inductive Visits (F : ℕ) (P : Program) : State → State → ℕ → List ℕ → Prop
  | nil (s : State) : Visits F P s s 0 []
  | cons {s t u : State} {i : Instr} {k : ℕ} {xs : List ℕ}
      (live : s.halted = false) (fetch : P[s.pc]? = some i)
      (step : run P 1 s = PMF.pure t) (tail : Visits F P t u k xs) :
      Visits F P s u (k+1) (high F s.mem i ++ xs)

theorem Visits.join (h : Visits F P s t k xs) (g : Visits F P t u j ys) :
    Visits F P s u (k+j) (xs ++ ys) := by
  induction h with
  | nil => simpa using g
  | cons live fetch step _ ih =>
    rw [Nat.succ_add, List.append_assoc]
    exact .cons live fetch step (ih g)

/-- This also bounds accesses at every intermediate observation of the run. -/
theorem Visits.atSteps (h : Visits F P s t k xs) :
    AtSteps P k s (fun v i => ∀ a ∈ memoryAddresses v i, F ≤ a → a ∈ xs) := by
  induction h with
  | nil => intro j hj; omega
  | @cons s t u i k xs _ fetch step _ ih =>
    intro j hj v hv live op hop a ha hi
    cases j with
    | zero =>
      obtain rfl : v = s := (PMF.mem_support_pure_iff _ _).mp hv
      obtain rfl : op = i := Option.some.inj (hop.symm.trans fetch)
      exact List.mem_append_left _ (List.mem_filter.mpr ⟨ha, decide_eq_true hi⟩)
    | succ j =>
      rw [Nat.add_comm, run_add, step, PMF.pure_bind] at hv
      exact List.mem_append_right _ (ih j (by omega) v hv live op hop a ha hi)

/-- Combine the exact RAM clock and write prefix with the ordered bank trace. -/
structure Trip (F : ℕ) (P : Program) (s t : State) (k c : ℕ) (E : Finset ℕ)
    (xs : List ℕ) : Prop extends Clear.Path P s t k c E where
  visits : Visits F P s t k xs

theorem Trip.join (h : Trip F P s t k c E xs) (g : Trip F P t u j b E ys) :
    Trip F P s u (k+j) (c+b) E (xs ++ ys) :=
  ⟨h.toPath.join g.toPath, h.visits.join g.visits⟩

theorem Trip.enlarge (h : Trip F P s t k c E xs) (sub : E ⊆ D) :
    Trip F P s t k c D xs := ⟨h.toPath.enlarge sub, h.visits⟩

theorem Trip.frame (h : Trip F P s t k c E xs) : SameOutside E s.mem t.mem :=
  h.toPath.frame

/-- Branches test signed values. An unconditional edge uses the ABI one. -/
theorem jump {r target : ℕ} {z : ℤ} (low : r < F)
    (live : s.halted = false) (fetch : P[s.pc]? = some (.jmpPos r target))
    (reg : s.mem r = z) :
    Trip F P s (testState r target s) 1
      (1 + addressBits r + addressBits target + bits z) E [] := by
  have path := test_run live fetch
  refine ⟨⟨path, rfl, ?_, ?_⟩, ?_⟩
  · change s.time + (1 + addressBits r + addressBits target + bits (s.mem r)) = _
    rw [reg]
  · intro j hj v hv _ i op a hit
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    obtain rfl : v = s := (PMF.mem_support_pure_iff _ _).mp hv
    obtain rfl : i = .jmpPos r target := Option.some.inj (op.symm.trans fetch)
    cases hit
  · simpa [high, memoryAddresses, Nat.not_le.mpr low] using
      Visits.cons (F := F) live fetch path (.nil _)

/-- Straight-line code emitted by the fixed named register allocation. -/
def emit (ops : Ops) : Program := ops.map (fun op => (op.lower bank 0).instruction)

theorem fragment_emit (ops : Ops) (pc : ℕ) :
    fragment ctl (lowered (block ops)) pc = emit ops :=
  Fresh.block_fragment ops pc

noncomputable def touches (F : ℕ) : Ops → Memory → List ℕ
  | [], _ => []
  | op :: tail, m =>
    let o := op.lower bank 0
    high F m o.instruction ++ touches F tail (o.eval m false)

theorem block_visits {w : Window} (safe : safeBlock w ops s.mem)
    (live : s.halted = false) (pl : At P s.pc (fragment ctl (lowered (block ops)) s.pc))
    (path : run P ops.length s = PMF.pure t) :
    Visits F P s t ops.length (touches F ops s.mem) := by
  induction ops generalizing s with
  | nil =>
    obtain rfl : t = s := (PMF.mem_support_pure_iff _ _).mp (by
      change t ∈ (run P ([] : Ops).length s).support
      rw [path, PMF.mem_support_pure_iff])
    exact .nil _
  | cons op ops ih =>
    let o := op.lower bank 0
    let v := s.advance (instructionCost s.mem o.instruction) (s.pc + 1)
      (o.eval s.mem false) false
    have first : P[s.pc]? = some o.instruction := pl.first 0 (by change 0 < 1; decide)
    have hs : run P 1 s = PMF.pure v := (run_one P s).trans (Address.op_step o live first safe.1)
    rw [List.length_cons, Nat.add_comm _ 1, run_add, hs, PMF.pure_bind] at path
    exact .cons live first hs (ih (s := v) safe.2.2 rfl pl.second path)

/-- Local safety is witnessed by the finite operands actually encountered.
The window is never used as a uniform time estimate. -/
def Fixed (ops : Ops) : Prop :=
  ∀ op ∈ ops, ∀ r, op.lower bank 0 ≠ .fairBit r

theorem certified (det : Fixed ops) (wr : writesIn E ops m) :
    ∃ w, safeBlock w ops m ∧
      Runs w (block ops) m ops.length E (fun u => u = evalBlock ops m) ∧
      PrefixIn (block ops) m ops.length E ∧ SameOutside E m (evalBlock ops m) := by
  obtain ⟨w, safe⟩ := Address.block_window ops m det
  exact ⟨w, safe, Runs.block ops safe wr rfl, prefixIn_block ops safe wr, evalBlock_frame wr⟩

/-- Eliminate the actual library certificate at an arbitrary placement. -/
theorem run_block (det : Fixed ops) (wr : writesIn E ops s.mem)
    (live : s.halted = false) (start : s.pc = pc) (pl : Placed P pc (emit ops)) (F : ℕ) :
    ∃ t, Trip F P s t ops.length (Address.blockCharge ops s.mem) E (touches F ops s.mem) ∧
      t.pc = pc + ops.length ∧ t.mem = evalBlock ops s.mem := by
  obtain ⟨w, safe, cert, _, _⟩ := certified det wr
  have atCode : At P s.pc (fragment ctl (lowered (block ops)) s.pc) := by
    rw [fragment_emit, start]
    exact pl
  obtain ⟨t, path, mem, _, _⟩ := Alu.run_certified safe rfl cert live atCode
  exact ⟨t, ⟨⟨path.path, path.live, path.time, path.writes⟩,
    block_visits safe live atCode path.path⟩, path.pc.trans (by rw [start]), mem⟩

end CVPRelease.Export
