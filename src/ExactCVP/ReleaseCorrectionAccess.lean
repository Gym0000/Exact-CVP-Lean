import ExactCVP.ReleaseCorrectionTrace

/-!
# Effective addresses, including indirect reads

For an address outside all inputs and the write prefix, change its word
to one wider than the uniform charge bound. Such a word cannot be loaded.
Up to any proposed first access both executions have the same PC and
agree away from that cell. This proves a dense address bound without
requiring anything about the initial contents of scratch or of the tail.
-/

namespace CVPRelease.Correction

open LinftySVP.Algorithm (Program State Memory Instr run bits deterministicState instructionCost)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.Layered (operands memoryAddresses AtSteps)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)

variable {e a b k j rate limit cells : ℕ} {P : Program} {s z : State} {m u : Memory} {i : Instr}

theorem operands_le (pay : instructionCost m i ≤ rate) :
    ∀ x ∈ operands m i, bits x ≤ rate := by
  have prod (x y : ℕ) : x+y ≤ (x+1)*(y+1) := by nlinarith
  cases i <;> simp only [instructionCost, FasterSVP.RAM.Instr.cost] at pay <;>
    simp [operands, bits]
  all_goals first | omega | (rename_i d a b; have := prod (FasterSVP.RAM.bits (m a)) (FasterSVP.RAM.bits (m b)); omega)

/-- The charged values include data at a loaded address and the source
of a store, even when only the pointer is needed by InstructionBounds. -/
def Access (cells rate : ℕ) (m : Memory) (i : Instr) : Prop :=
  (∀ a ∈ memoryAddresses m i, a < cells) ∧ ∀ x ∈ operands m i, bits x ≤ rate

theorem Access.bounds (h : Access cells rate m i) :
    LinftySVP.WordRAM.Compiler.InstructionBounds cells rate m i := by
  obtain ⟨addr, value⟩ := h
  cases i <;> simp [memoryAddresses, operands, LinftySVP.WordRAM.Compiler.InstructionBounds]
    at addr value ⊢ <;> tauto

private theorem agree_step (bank : bankOK i = true) (high : 30 ≤ a)
    (same : ∀ x, x ≠ a → u x = m x) (large : rate < bits (u a))
    (paid : instructionCost u i ≤ rate) (away : writeTarget m i ≠ some a) (pc : ℕ) :
    a ∉ memoryAddresses m i ∧ (i.exec pc u).1 = (i.exec pc m).1 ∧
    ∀ x, x ≠ a → (i.exec pc u).2 x = (i.exec pc m).2 x := by
  have read (x : ℕ) (hx : x < 30) : u x = m x := same x (by omega)
  cases i with
  | load d p =>
    simp [bankOK] at bank
    have safe : (m p).toNat ≠ a := by
      intro eq
      have h := operands_le paid (u (u p).toNat) (by simp [operands])
      rw [read p bank.2, eq] at h
      omega
    simp only [memoryAddresses, List.mem_cons, List.not_mem_nil, or_false, not_or,
      FasterSVP.RAM.Instr.exec, read p bank.2, same _ safe]
    exact ⟨⟨by omega, by omega, Ne.symm safe⟩, trivial,
      fun x hx => by simp only [Finsupp.update_apply, same x hx]⟩
  | store p d =>
    simp [bankOK] at bank
    simp [writeTarget] at away
    simp only [memoryAddresses, List.mem_cons, List.not_mem_nil, or_false, not_or,
      FasterSVP.RAM.Instr.exec, read p bank.1, read d bank.2]
    exact ⟨⟨by omega, by omega, Ne.symm away⟩, trivial,
      fun x hx => by simp only [Finsupp.update_apply, same x hx]⟩
  | halt | randBit => simp [bankOK] at bank
  | _ =>
    simp [bankOK] at bank
    simp (disch := omega) only [memoryAddresses, List.mem_cons, List.not_mem_nil,
      or_false, not_or, FasterSVP.RAM.Instr.exec, read, true_and, Finsupp.update_apply]
    (repeat' apply And.intro) <;> first | omega |
      (intro x hx; simp only [same x hx])

private theorem trace_next {v : State} (h : run P j s = PMF.pure v)
    (live : v.halted = false) (get : P[v.pc]? = some i)
    (nh : i ≠ .halt) (nr : ∀ d, i ≠ .randBit d) :
    run P (j+1) s = PMF.pure (deterministicState v i) := by
  rw [Input.continue_run h, LinftySVP.Algorithm.run_one,
    LinftySVP.Algorithm.step_deterministic P v i live get nh nr]

/-- Replay with a single changed high cell. The two clocks may differ. -/
private theorem avoid (h : Trace (image e) s k rate)
    (wr : WritePrefix (image e) s k (Finset.range limit))
    (high : 30 ≤ a) (outside : limit ≤ a)
    {t r : State} {l : ℕ} (alt : Trace (image e) t l rate)
    (law : run (image e) l t = PMF.pure r) (exitPC : r.pc = e+120)
    (fw : WritePrefix (image e) t l (Finset.range limit))
    (start : t.pc = s.pc) (eq : ∀ x, x ≠ a → t.mem x = s.mem x)
    (large : rate < bits (t.mem a)) (early : j < k)
    (path : run (image e) j s = PMF.pure z) (fetch : (image e)[z.pc]? = some i) :
    a ∉ memoryAddresses z.mem i := by
  have pair (p : ℕ) (hp : p ≤ k) : p ≤ l ∧
      ∃ v w, run (image e) p s = PMF.pure v ∧ run (image e) p t = PMF.pure w ∧
        w.pc = v.pc ∧ (∀ x, x ≠ a → w.mem x = v.mem x) ∧
        (∀ q, q+1 = p → ∀ y op, run (image e) q s = PMF.pure y →
          (image e)[y.pc]? = some op → a ∉ memoryAddresses y.mem op) := by
    induction p with
    | zero => exact ⟨Nat.zero_le _, s, t, rfl, rfl, start, eq, fun _ bad => by omega⟩
    | succ p ih =>
      obtain ⟨le, v, w, hv, hw, pos, agree, _⟩ := ih (by omega)
      obtain ⟨v', op, hv', live, get, nh, nr, _⟩ := h p hp
      have ev := pure_eq (hv'.symm.trans hv)
      subst v'
      have lt : p < l := by
        apply lt_of_le_of_ne le
        intro same
        subst p
        have ew := pure_eq (hw.symm.trans law)
        rw [ew, exitPC] at pos
        have := (image_fetch get nh).2.1
        omega
      obtain ⟨w', op', hw', running, found, _, _, pay⟩ := alt p lt
      have ew := pure_eq (hw'.symm.trans hw)
      subst w'
      rw [pos, get, Option.some.injEq] at found
      subst op'
      have big : rate < bits (w.mem a) := by
        rw [fw.frame p lt.le w (by rw [hw]; simp) a (by simp; omega)]
        exact large
      have away : writeTarget v.mem op ≠ some a := by
        intro hit
        have ha := wr p hp v (by rw [hv]; simp) live op get a hit
        exact (Nat.not_lt.mpr outside) (Finset.mem_range.mp ha)
      obtain ⟨miss, pc, keep⟩ := agree_step (image_fetch get nh).2.2.1 high
        agree big pay away v.pc
      refine ⟨lt, _, _, trace_next hv live get nh nr,
        trace_next hw running (show (image e)[w.pc]? = some op by rw [pos, get]) nh nr, ?_, ?_, ?_⟩
      · change (op.exec w.pc w.mem).1 = _
        rw [pos]; exact pc
      · change ∀ x, x ≠ a → (op.exec w.pc w.mem).2 x = _
        rw [pos]; exact keep
      · rintro q e' y op'' hy hy'
        obtain rfl := Nat.succ.inj e'
        obtain rfl := pure_eq (hy.symm.trans hv)
        rw [get, Option.some.injEq] at hy'
        exact hy' ▸ miss
  obtain ⟨_, _, _, _, _, _, _, hlast⟩ := pair (j+1) early
  exact hlast j rfl z i path fetch

theorem access_of_variants (h : Trace (image e) s k rate)
    (wr : WritePrefix (image e) s k (Finset.range limit))
    (low : 30 ≤ cells) (fit : limit ≤ cells)
    (variant : ∀ a, cells ≤ a → ∀ d : ℤ, ∃ l r,
      let t := {s with mem := s.mem.update a d}
      Trace (image e) t l rate ∧ run (image e) l t = PMF.pure r ∧ r.pc = e+120 ∧
      WritePrefix (image e) t l (Finset.range limit))
    (place : LinftySVP.Algorithm.Structured.At P e (code e)) :
    AtSteps P k s (Access cells rate) := by
  intro j hj v hv _ i fetch
  obtain ⟨w, op, hw, _, get, nh, _, paid⟩ := h j hj
  rw [h.link place hj.le, hw, PMF.mem_support_pure_iff] at hv
  subst v
  rw [(image_fetch get nh).2.2.2 P place, Option.some.injEq] at fetch
  subst i
  refine ⟨?_, operands_le paid⟩
  intro a ha
  by_contra! high
  let d : ℤ := ↑(2^rate : ℕ)
  obtain ⟨l, r, alt, law, out, fw⟩ := variant a high d
  refine avoid h wr (low.trans high) (fit.trans high) alt law out fw rfl
    (fun x hx => by simp [Finsupp.update_apply, hx]) ?_ hj hw get ha
  change rate < bits (s.mem.update a d a)
  simp only [Finsupp.update_apply, ↓reduceIte]
  change rate < (2^rate : ℕ).size
  exact lt_of_not_ge fun le => (Nat.lt_irrefl _) (Nat.size_le.mp le)

end CVPRelease.Correction

#print axioms CVPRelease.Correction.access_of_variants
