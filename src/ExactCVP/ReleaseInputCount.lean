import ExactCVP.ReleaseInputCompose

/-!
# The count block inside the 88 instructions

The last two instructions are a fixed structured Text. To locate their
execution inside the original run, first work with the loader alone.
All jumps target addresses at most 86, so a live return at 88 must pass
through 86 and 87. The extension theorem then restores the arbitrary host.
This identifies the precise input memory of the block without a preload.
-/

namespace CVPRelease.Input

open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.Structured (SameOutside)
open RSA.RAM.Lib.Compose
open RSA.RAM.Lib (PrefixIn)

variable {P : LinftySVP.Algorithm.Program} {s z : LinftySVP.Algorithm.State}
  {u : LinftySVP.Algorithm.Memory} {j : ℕ} {xs tail : List Bool} {zs : List ℤ}

/-- The two final instructions, shared by the clean and truncated exits. -/
def countOps : Ops :=
  [.const ⟨10, by decide⟩ 30, .sub ⟨11, by decide⟩ ⟨7, by decide⟩ ⟨10, by decide⟩]

def countText : Text := block countOps

def countWrites : Finset ℕ := Finset.Ico 10 12

/-- The compiled block is already inside the original text, at any base PC. -/
theorem count_at {e : ℕ} (place : LinftySVP.Algorithm.Structured.At P e (code e)) :
    LinftySVP.Algorithm.Structured.At P (e + 86)
      (LinftySVP.Algorithm.Structured.fragment ctl (lowered countText) (e + 86)) := by
  intro i hi
  change i < 2 at hi
  rw [Nat.add_assoc]
  refine (place (86 + i) (by rw [code_length]; omega)).trans ?_
  interval_cases i <;> rfl

/-- No hypothesis on either scratch cell. Only the already committed cursor
is read. The two writes account for the count register in the public result. -/
private theorem count_block {L n : ℕ} (cursor : u 7 = ↑(30 + n)) (fit : n ≤ L) :
    safeBlock (window L) countOps u ∧ writesIn countWrites countOps u ∧
      evalBlock countOps u 10 = 30 ∧ evalBlock countOps u 11 = ↑n := by
  have high : 30 + n ≤ (window L).hi := by change 30 + n ≤ 258 + 33 * L; omega
  have addr := address_word (w := window L) high
  have base := address_word (w := window L) (i := 30) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · simp [countOps, safeBlock, safeOp, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.instruction, LinftySVP.Algorithm.Structured.Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, cursor]
    simp only [Nat.cast_add, Nat.cast_ofNat] at addr base
    (repeat' apply And.intro) <;> first | assumption | omega
  · simp [countOps, writesIn, countWrites, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.writeAddress]
  · simp [countOps, evalBlock, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply, cursor]

/-- Returning count fragment from any cursor and with arbitrary scratch contents. -/
theorem count_runs {L n : ℕ} (cursor : u 7 = ↑(30 + n)) (fit : n ≤ L) :
    Runs (window L) countText u 2 countWrites
      (fun a => a = evalBlock countOps u ∧ a 10 = 30 ∧ a 11 = ↑n) := by
  obtain ⟨safe, writes, data⟩ := count_block cursor fit
  exact Runs.block countOps safe writes ⟨rfl, data⟩

private theorem jump_bound {a b : ℕ} (h : FasterSVP.RAM.Instr.jmpPos a b ∈ loader) :
    b ≤ 86 := by
  let fits : LinftySVP.Algorithm.Instr → Bool
    | .jmpPos _ target => decide (target ≤ 86)
    | _ => true
  have all : loader.all fits = true := rfl
  exact of_decide_eq_true (List.all_eq_true.mp all _ h)

private theorem loader_pure (s : LinftySVP.Algorithm.State) (j : ℕ) :
    ∃ v, LinftySVP.Algorithm.run loader j s = PMF.pure v := by
  induction j generalizing s with
  | zero => exact ⟨s, rfl⟩
  | succ j ih =>
    have det : ∃ v, LinftySVP.Algorithm.step loader s = PMF.pure v := by
      by_cases stopped : s.halted = true
      · exact ⟨s, LinftySVP.Algorithm.step_halted _ _ stopped⟩
      unfold LinftySVP.Algorithm.step FasterSVP.RAM.step
      rw [ite_eq_right stopped]
      cases fetch : loader[s.pc]? with
      | none => exact ⟨_, rfl⟩
      | some i =>
        have ok := List.all_eq_true.mp (code_clean 0) i (List.mem_of_getElem? fetch)
        cases i <;> first | exact ⟨_, rfl⟩ | contradiction
    obtain ⟨v, hv⟩ := det
    change ∃ v, (LinftySVP.Algorithm.step loader s).bind (LinftySVP.Algorithm.run loader j) = _
    rw [hv, PMF.pure_bind]
    exact ih v

/-- A live step to either of the last two PCs can only come from the
preceding instruction. Neither of those two instructions changes cell 7. -/
private theorem previous (law : LinftySVP.Algorithm.run loader (j + 1) s = PMF.pure z)
    (live : z.halted = false) (lo : 87 ≤ z.pc) (hi : z.pc ≤ 88) :
    ∃ v, LinftySVP.Algorithm.run loader j s = PMF.pure v ∧
      v.halted = false ∧ v.pc + 1 = z.pc ∧ v.mem 7 = z.mem 7 := by
  obtain ⟨v, prefixLaw⟩ := loader_pure s j
  rw [LinftySVP.Algorithm.run_add, prefixLaw, PMF.pure_bind, LinftySVP.Algorithm.run_one] at law
  have supported : z ∈ (LinftySVP.Algorithm.step loader v).support := by rw [law]; simp
  have active : v.halted = false := by
    by_contra! h
    rw [LinftySVP.Algorithm.step_halted _ _ (by simpa using h), PMF.mem_support_pure_iff] at supported
    exact h (supported ▸ live)
  have pos : v.pc + 1 = z.pc := by
    unfold LinftySVP.Algorithm.step FasterSVP.RAM.step at supported
    simp only [active, Bool.false_eq_true, ite_false] at supported
    cases fetch : loader[v.pc]? with
    | none =>
      rw [fetch, PMF.mem_support_pure_iff] at supported
      rw [supported] at live
      contradiction
    | some i =>
      have ok := List.all_eq_true.mp (code_clean 0) i (List.mem_of_getElem? fetch)
      rw [fetch] at supported
      cases i with
      | randBit => contradiction
      | halt =>
        rw [PMF.mem_support_pure_iff] at supported
        rw [supported] at live
        contradiction
      | jmpPos a b =>
        have low := jump_bound (List.mem_of_getElem? fetch)
        rw [PMF.mem_support_pure_iff] at supported
        rw [supported] at lo ⊢
        simp only [FasterSVP.RAM.State.advance, FasterSVP.RAM.Instr.exec] at lo ⊢
        by_cases jump : 0 < v.mem a
        · rw [ite_eq_left jump] at lo
          omega
        · rw [ite_eq_right jump]
      | _ => rw [PMF.mem_support_pure_iff] at supported; rw [supported]; rfl
  refine ⟨v, prefixLaw, active, pos, ?_⟩
  have last : v.pc = 86 ∨ v.pc = 87 := by omega
  rcases last with first | second
  · have fetch : loader[v.pc]? = some (.const 10 30) := by rw [first]; rfl
    rw [LinftySVP.Algorithm.step_const _ _ _ _ active fetch,
      PMF.mem_support_pure_iff] at supported
    rw [supported]
    simp [LinftySVP.Algorithm.constState, FasterSVP.RAM.State.advance, Finsupp.update_apply]
  · have fetch : loader[v.pc]? = some (.sub 11 7 10) := by rw [second]; rfl
    rw [LinftySVP.Algorithm.step_deterministic _ _ _ active fetch (by simp) (by simp),
      PMF.mem_support_pure_iff] at supported
    rw [supported]
    simp [LinftySVP.Algorithm.deterministicState, FasterSVP.RAM.State.advance,
      FasterSVP.RAM.Instr.exec, Finsupp.update_apply]

private theorem at_count (h : Loaded loader xs tail zs j z) :
    ∃ k v, j = k + 2 ∧ LinftySVP.Algorithm.execute loader xs k = PMF.pure v ∧
      v.pc = 86 ∧ v.halted = false ∧ v.mem 7 = ↑(30 + zs.length) := by
  have pc : z.pc = 88 := h.pc
  have law := h.law
  cases j with
  | zero =>
    have eq : z ∈ (LinftySVP.Algorithm.run loader 0
        (LinftySVP.Algorithm.init (LinftySVP.Algorithm.loadBits xs))).support := by
      rw [law]; simp
    have same : z = LinftySVP.Algorithm.init (LinftySVP.Algorithm.loadBits xs) :=
      (PMF.mem_support_pure_iff _ _).mp eq
    rw [same] at pc
    contradiction
  | succ j =>
    obtain ⟨w, hw, live, pos, keep⟩ := previous law h.live (by omega) pc.le
    cases j with
    | zero =>
      have same : w = LinftySVP.Algorithm.init (LinftySVP.Algorithm.loadBits xs) :=
        (PMF.mem_support_pure_iff _ _).mp
          (show w ∈ (LinftySVP.Algorithm.run loader 0
            (LinftySVP.Algorithm.init (LinftySVP.Algorithm.loadBits xs))).support by rw [hw]; simp)
      have : w.pc = 0 := by rw [same]; rfl
      omega
    | succ k =>
      obtain ⟨v, hv, active, prev, last⟩ := previous hw live (by omega) (by omega)
      exact ⟨k, v, rfl, hv, by omega, active, last.trans (keep.trans h.result.next)⟩

/-- An actual factorization of the raw run, with the two-step Text ending
at the same state z as the original parser. The Steps, prefix and frame
are for this block inside the loader, with no added instructions. -/
structure Counted (P : LinftySVP.Algorithm.Program) (xs : List Bool) (zs : List ℤ)
    (j : ℕ) (z : LinftySVP.Algorithm.State) : Prop where
  split : ∃ k v, j = k + 2 ∧ LinftySVP.Algorithm.execute P xs k = PMF.pure v ∧
    v.pc = 86 ∧ v.halted = false ∧ v.mem 7 = ↑(30 + zs.length) ∧
    Runs (window xs.length) countText v.mem 2 countWrites
      (fun a => a = z.mem ∧ a 10 = 30 ∧ a 11 = ↑zs.length) ∧
    PrefixIn countText v.mem 2 countWrites ∧ SameOutside countWrites v.mem z.mem ∧
    Span (window xs.length) 88 P v z 2

theorem count_in_loader (h : Loaded loader xs tail zs j z) (fit : zs.length ≤ xs.length)
    (place : LinftySVP.Algorithm.Structured.At P 0 loader) : Counted P xs zs j z := by
  obtain ⟨k, v, eq, before, pc, live, cursor⟩ := at_count h
  have start : LinftySVP.Algorithm.run P k
      (LinftySVP.Algorithm.init (LinftySVP.Algorithm.loadBits xs)) = PMF.pure v :=
    (run_extension h.law h.live place (by omega : k ≤ j)).trans before
  have finish := (h.link place).law
  rw [eq, LinftySVP.Algorithm.run_add, start, PMF.pure_bind] at finish
  have atPC : LinftySVP.Algorithm.Structured.At P v.pc
      (LinftySVP.Algorithm.Structured.fragment ctl (lowered countText) v.pc) := by
    rw [pc]
    exact count_at (e := 0) place
  obtain ⟨safe, writes, base, count⟩ := count_block cursor fit
  have steps : Steps (window xs.length) countText v.mem (evalBlock countOps v.mem) 2 :=
    Steps.block countOps safe
  obtain ⟨y, out, _, _, path⟩ := steps v rfl
  have span := path P live atPC 88 (by rw [pc]; exact le_rfl)
  have same : y = z := by
    have hy : y ∈ (LinftySVP.Algorithm.run P 2 v).support := by rw [span.run]; simp
    rwa [finish, PMF.mem_support_pure_iff] at hy
  subst y
  have runs := count_runs cursor fit
  refine ⟨k, v, eq, start, pc, live, cursor, runs.result ?_, prefixIn_block countOps safe writes,
    ?_, span⟩
  · exact fun _ _ ha => ⟨ha.1.trans out.symm, ha.2⟩
  · rw [out]
    exact evalBlock_frame writes

end CVPRelease.Input

#print axioms CVPRelease.Input.countOps
#print axioms CVPRelease.Input.countText
#print axioms CVPRelease.Input.count_runs
#print axioms CVPRelease.Input.count_in_loader
