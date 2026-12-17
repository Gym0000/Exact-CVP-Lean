import ExactCVP.ReleaseWinnerRAMStream

namespace CVPRelease.WinnerRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open StableLast (Area)
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, bits → bitCount,
  addressBits → addrBits, run → execute
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → opWrite

variable {W : Window} {B : Bases} {u K w k n a : ℕ}
variable {key : Fin u → ℕ} {score : Fin u → ℤ} {i : Fin u}
variable {m v z : Mem}

open Winners (Cell revise scan)
variable {c : Option (Cell u)}

/-! # Last-occurrence compaction with stable original ID order -/

structure Ready (B : Bases) (key : Fin u → ℕ) (score : Fin u → ℤ) (m : Mem) : Prop where
  input : Input B key score m
  dict : Dictionary B key score (List.finRange u) m

theorem Ready.motion (lay : Layout W B u K) (h : Ready B key score m)
    (fr : SameOutside Radix.motion m v) : Ready B key score v :=
  ⟨h.input.keep lay (fr.mono (motion_sub ..)), h.dict.motion lay fr⟩

theorem Ready.output (lay : Layout W B u K) (fit : Fits K w key score)
    (h : Ready B key score m) (len : n ≤ u)
    (fr : SameOutside (WinnerRAM.output B n) m v) : Ready B key score v := by
  have eq (a : ℕ) (ha : a ∈ tables B K) : v a = m a := by
    have high := lay.high (Finset.mem_union_left _ ha)
    have free := Finset.disjoint_left.mp lay.dest ha
    rw [mem_rg] at free
    apply fr
    rw [mem_output, mem_aux]
    omega
  refine ⟨h.input.keep lay (fr.mono (output_sub B K len)), ?_⟩
  intro r
  have := fit.keyLt r
  apply (h.dict r).keep <;> apply eq <;> rw [mem_tables] <;> omega

theorem emit_row (lay : Layout W B u K) (fit : Fits K w key score)
    (h : Ready B key score m) (idx : m 20 = (i.val : ℤ)) (one : m 23 = 1)
    (data : Stream B (emitted key score i.val) m) :
    Costed W emitRow m 19 (output B (Winners.ids key score).length)
      (Stream B (emitted key score (i.val+1))) := by
  obtain ⟨d, hd, le, last, id, _⟩ := h.dict.lookup i
  have sub : {24} ∪ ({26,27} ∪ output B (Winners.ids key score).length) ⊆
      output B (Winners.ids key score).length := by
    simp [Finset.insert_subset_iff, mem_output, mem_aux]
  refine Costed.mono ?_ sub (le_refl 19) (fun _ _ hv => hv)
  apply (key_run lay fit h.input idx).seq (j := 5+12)
  intro s fs word
  have lh := lay.last.high
  have wh := lay.winner.high
  apply (test_run lay (fit.keyLt i) i d.last ((fs 213 (by simp)).trans h.input.args.last)
    ((fs 20 (by simp)).trans idx) ((fs 23 (by simp)).trans one) word
    ((fs _ (by rw [Finset.mem_singleton]; omega)).trans last)).seq (j := 12)
  intro v fv flag
  have fr := fs.union_trans fv
  have saved := data.keep lay (fr.mono (by simp [Finset.insert_subset_iff, mem_regs]))
  have limit := emitted_bound key score (i.val+1)
  rw [emitted_step hd] at limit ⊢
  apply conditional_emit lay (fit.keyLt i) ((fr 214 (by simp)).trans h.input.args.winner)
    ((fr 216 (by simp)).trans h.input.args.out) ((fv 24 (by simp)).trans word)
    ((fr 23 (by simp)).trans one) saved i d _ le flag (ids_le key score) limit
  apply Eq.trans _ id
  apply fr
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem collect_sweep (lay : Layout W B u K) (fit : Fits K w key score)
    (h : Ready B key score m) (zero : m 220 = 0) :
    Costed W (sweep emitRow) m (sweepTicks u 19)
      (Radix.motion ∪ output B (Winners.ids key score).length)
      (fun v => Ready B key score v ∧ Stream B (Winners.ids key score) v) := by
  let I (j : ℕ) (s : Mem) := Ready B key score s ∧ Stream B (emitted key score j) s
  have init : I 0 m := by
    refine ⟨h, ?_⟩
    rw [emitted_zero]
    exact ⟨fun _ hj => (Nat.not_lt_zero _ hj).elim, by simpa using zero⟩
  have stable : ∀ j {s v}, SameOutside Radix.motion s v → I j s → I j v := by
    rintro j s v fr ⟨read, written⟩
    exact ⟨read.motion lay fr, written.keep lay (fr.mono Finset.subset_union_left)⟩
  have step : ∀ i : Fin u, ∀ s, s 20 = (i.val : ℤ) → s 23 = 1 → I i.val s →
      Costed W emitRow s 19 (output B (Winners.ids key score).length) (I (i.val+1)) := by
    rintro i s idx one ⟨read, written⟩
    apply (emit_row lay fit read idx one written).result
    intro v fr next
    exact ⟨read.output lay fit (ids_le key score) fr, next⟩
  apply (sweep_run I lay.keys.room lay.keys.count h.input.args.rows (avoid_output lay _)
    init stable step).result
  rintro v _ ⟨read, written⟩
  exact ⟨read, by rwa [emitted_full] at written⟩

/-- Only the count is reset. Neither the written prefix nor the unused
suffix of the destination is ever loaded. -/
theorem collect_run (lay : Layout W B u K) (fit : Fits K w key score)
    (h : Ready B key score m) :
    Costed W collect m (1+sweepTicks u 19) (Radix.motion ∪ output B (Winners.ids key score).length)
      (fun v => Ready B key score v ∧ Stream B (Winners.ids key score) v) := by
  have sub : {220} ∪ (Radix.motion ∪ output B (Winners.ids key score).length) ⊆
      Radix.motion ∪ output B (Winners.ids key score).length := by
    simp [output]
  refine Costed.mono ?_ sub (le_refl _) (fun _ _ hv => hv)
  apply (reset_run lay.keys.room m).seq
  intro s fr zero
  exact collect_sweep lay fit (h.output lay fit le_rfl (fr.mono (by simp [output]))) zero

#print axioms emit_row
#print axioms collect_run

end CVPRelease.WinnerRAM
