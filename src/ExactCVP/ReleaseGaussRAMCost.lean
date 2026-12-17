import ExactCVP.ReleaseGaussRAMTrace

/-!
# Real time and sparse space

The summands in the time equation are the prices of the instructions
fetched at the successive physical states. The same states give the
peak bound. A cell whose initial value was large is covered by the
caller's space until the first write to it.
-/

namespace CVPRelease.GaussRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Series
open LinftySVP.WordRAM.Compiler
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

theorem writes_card : writes.card = 19 := by decide

private theorem image_writes : (image.filterMap (writeTarget 0)).toFinset = writes := by
  have pass (p : ℕ) :
      (fragment ctl (lowered AtanLoop.atanText) p).filterMap (writeTarget 0) =
      [20,21,22,23,24,25,26,27,28,29,256,30,31,20,20,21,22,23,24,25,256] := rfl
  have rest (p : ℕ) : (fragment ctl (lowered ExpLoop.text) p).filterMap (writeTarget 0) =
      [21,22,23,24,25,26,256,24,26,23,21,21,22,26,256,20,20,26,20] := rfl
  have prep (p : ℕ) : (fragment ctl (lowered prepareText) p).filterMap (writeTarget 0) =
      [200,201,25,26,202,202,203,256,203,26,256] := rfl
  have split (a b : Text) (p : ℕ) :
      (fragment ctl (lowered (.seq a b)) p).filterMap (writeTarget 0) =
      (fragment ctl (lowered a) p).filterMap (writeTarget 0) ++
      (fragment ctl (lowered b) (p+(lowered a).size)).filterMap (writeTarget 0) := by
    change (fragment ctl (.seq (lowered a) (lowered b)) p).filterMap _ = _
    rw [fragment_seq, List.filterMap_append]
  have front : image.filterMap (writeTarget 0) =
      [20,20,20,256] ++ (fragment ctl (lowered activeText) 6).filterMap (writeTarget 0) := by
    unfold image text
    rw [split]
    change _ ++ (fragment ctl (.ifPos 20 (lowered activeText) (lowered zeroText)) 2).filterMap _ = _
    rw [fragment_ifPos, List.filterMap_append]
    rfl
  rw [front]
  simp only [activeText, AtanLoop.piText, split, pass, prep, rest, List.toFinset_append]
  decide

/-- Every member of the frame is an actual destination in the placed
instruction list. No store depends on the initial memory. -/
theorem writes_exact (base : ℕ) (m : Memory) :
    ((fragment ctl (lowered text) base).filterMap (writeTarget m)).toFinset = writes := by
  rw [image_at, ← image_writes]
  apply congrArg List.toFinset
  rw [List.filterMap_map]
  apply List.filterMap_congr
  intro i hi
  have ok := List.all_eq_true.mp image_direct i hi
  cases i <;> first | rfl | cases ok

/-- A price trace witnesses the fetch and the state transition for each
summand, starting from the caller's actual entry state. -/
structure PriceTrace (P : Program) (s z : State) (n : ℕ)
    (q : ℕ → State) (op : ℕ → Instr) : Prop where
  start : q 0 = s
  finish : q n = z
  path : ∀ j ≤ n, run P j s = PMF.pure (q j)
  fetch : ∀ j < n, P[(q j).pc]? = some (op j)
  next : ∀ j < n, q (j+1) = deterministicState (q j) (op j)

variable {s z : State} {P : Program} {n d : ℕ} {q : ℕ → State} {op : ℕ → Instr}

theorem PriceTrace.support (t : PriceTrace P s z n q op) {j : ℕ} (hj : j ≤ n) :
    q j ∈ (run P j s).support := by
  rw [t.path j hj]
  exact (PMF.mem_support_pure_iff _ _).mpr rfl

theorem PriceTrace.time (t : PriceTrace P s z n q op) :
    z.time = s.time + ∑ j ∈ Finset.range n, instructionCost (q j).mem (op j) := by
  suffices ∀ i ≤ n, (q i).time = s.time + ∑ j ∈ Finset.range i, instructionCost (q j).mem (op j) by
    rw [← t.finish]
    exact this n le_rfl
  intro i hi
  induction i with
  | zero => simp [t.start]
  | succ i ih =>
    rw [t.next i hi, Finset.sum_range_succ, ← Nat.add_assoc, ← ih (by omega)]
    rfl

theorem DirectPrefix.trace (p : DirectPrefix P s n d) (runZ : run P n s = PMF.pure z) :
    ∃ q op, PriceTrace P s z n q op := by
  induction n generalizing s with
  | zero =>
    have eq : s = z := ExpLoop.same_state runZ
    exact ⟨fun _ => s, fun _ => .halt, rfl, eq,
      fun j hj => by obtain rfl := Nat.eq_zero_of_le_zero hj; rfl,
      fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨live, i, fetch, ok, _⟩ := p 0 (by omega) s ((PMF.mem_support_pure_iff _ _).mpr rfl)
    let u := deterministicState s i
    have first := direct_step ok live fetch
    have split (j : ℕ) : run P (j+1) s = run P j u := by
      change (step P s).bind (run P j) = _
      rw [first, PMF.pure_bind]
    have tail : DirectPrefix P u n d := by
      intro j hj v hv
      exact p (j+1) (by omega) v (by rwa [split])
    rw [split] at runZ
    obtain ⟨v, ops, t⟩ := ih tail runZ
    refine ⟨fun j => Nat.casesOn j s v, fun j => Nat.casesOn j i ops,
      rfl, t.finish, ?_, ?_, ?_⟩
    · rintro (_ | j) hj
      · rfl
      · rw [split]
        exact t.path j (by omega)
    · rintro (_ | j) hj
      · exact fetch
      · exact t.fetch j (by omega)
    · rintro (_ | j) hj
      · exact t.start
      · exact t.next j (by omega)

/-- Even a product of two maximal operands needs at most twice the
data width. One spare bit also handles the carry at width zero. -/
theorem written_bits {m : Memory} {i : Instr} (ok : direct i = true)
    (bound : InstructionBounds 258 d m i) (pc a : ℕ) :
    (i.exec pc m).2 a = m a ∨ bits ((i.exec pc m).2 a) ≤ 2*d+1 := by
  have upd (r : ℕ) (v : ℤ) (hv : bits v ≤ 2*d+1) :
      (m.update r v) a = m a ∨ bits ((m.update r v) a) ≤ 2*d+1 := by
    by_cases e : a = r
    · right
      simpa [e] using hv
    · left
      simp [Finsupp.update_apply, e]
  cases i with
  | const r v => exact upd r v (bound.2.trans (by omega))
  | add r l b => exact upd r _ ((bits_add_bound _ _ bound.2.2.2.1 bound.2.2.2.2).trans (by omega))
  | sub r l b => exact upd r _ ((bits_sub_bound _ _ bound.2.2.2.1 bound.2.2.2.2).trans (by omega))
  | mul r l b =>
    exact upd r _ ((AtanLoop.product_bits bound.2.2.2.1 bound.2.2.2.2).trans (by omega))
  | ediv r l b =>
    have div : bits (m l / m b) ≤ bits (m l) := Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)
    exact upd r _ ((div.trans bound.2.2.2.1).trans (by omega))
  | jmpPos => exact Or.inl rfl
  | _ => cases ok

/-- The bound applies to arbitrary initial clock and peak fields. -/
theorem PriceTrace.peak (t : PriceTrace P s z n q op) (p : DirectPrefix P s n d)
    (wr : WritePrefix P s n writes) :
    z.peak ≤ max s.peak (space s.mem + 19*(2*d+11)) := by
  have changed (j : ℕ) (hj : j ≤ n) (a : ℕ) :
      (q j).mem a = s.mem a ∨ bits ((q j).mem a) ≤ 2*d+1 := by
    induction j with
    | zero => rw [t.start]; exact Or.inl rfl
    | succ j ih =>
      obtain ⟨_, i, fetch, ok, bound⟩ := p j hj (q j) (t.support (by omega))
      obtain rfl := Option.some.inj (fetch.symm.trans (t.fetch j hj))
      rw [t.next j hj]
      rcases written_bits ok bound (q j).pc a with eq | small
      · change (((op j).exec (q j).pc (q j).mem).2 a = _ ∨ bits (((op j).exec (q j).pc (q j).mem).2 a) ≤ _)
        rw [eq]
        exact ih (by omega)
      · exact Or.inr small
  have size (j : ℕ) (hj : j ≤ n) : space (q j).mem ≤ space s.mem + 19*(2*d+11) := by
    rw [← writes_card]
    apply ExpLoop.space_changes (d := 2*d+1)
    intro a
    by_cases hit : a ∈ writes
    · rcases changed j hj a with same | small
      · exact Or.inl same
      · refine Or.inr ⟨hit, ?_, small⟩
        rw [mem_writes] at hit
        exact Nat.size_le_size (show a ≤ 256 by omega)
    · exact Or.inl (wr.frame j hj _ (t.support hj) a hit)
  suffices ∀ j ≤ n, (q j).peak ≤ max s.peak (space s.mem + 19*(2*d+11)) by
    rw [← t.finish]
    exact this n le_rfl
  intro j hj
  induction j with
  | zero => rw [t.start]; exact le_max_left ..
  | succ j ih =>
    have current := size (j+1) hj
    rw [t.next j hj] at current ⊢
    exact max_le (ih (by omega)) (current.trans (le_max_right ..))

end CVPRelease.GaussRAM
