import ExactCVP.ReleaseWinnerRAMCompare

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

/-! # Physical implementation of one visit -/

def rowWrites (B : Bases) (k : ℕ) := aux ∪ {B.last+k, B.winner+k, B.best+k}

theorem mem_rowWrites : a ∈ rowWrites B k ↔
    a ∈ aux ∨ a = B.last+k ∨ a = B.winner+k ∨ a = B.best+k := by
  simp only [rowWrites, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]

theorem row_sub (B : Bases) (key : Fin u → ℕ) (i : Fin u) :
    rowWrites B (key i) ⊆ aux ∪ touched B key := by
  intro j hj
  rcases mem_rowWrites.mp hj with h | rfl | rfl | rfl
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ (used_mem ..)))
  · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ (used_mem ..)))
  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (used_mem ..))

theorem writes_update (B : Bases) (k : ℕ) :
    {24} ∪ (stampWrites B k ∪ (cmpWrites ∪ pairWrites B k)) ⊆ rowWrites B k := by
  intro j hj
  simp only [stampWrites, cmpWrites, pairWrites, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, mem_rg] at hj
  rw [mem_rowWrites, mem_aux]
  omega

theorem Resident.other {r : ℕ} (lay : Layout W B u K)
    (hk : k < K) (hr : r < K) (hne : r ≠ k)
    (fr : SameOutside (rowWrites B k) m v) (h : Resident B score r c m) :
    Resident B score r c v := by
  have wh := lay.winner.high
  have bh := lay.best.high
  have lh := lay.last.high
  have lw := lay.lw
  have lb := lay.lb
  have wb := lay.wb
  unfold apart at lw lb wb
  apply h.keep <;> apply fr <;> rw [mem_rowWrites, mem_aux] <;> omega

theorem Resident.low (lay : Layout W B u K) (h : Resident B score k c m)
    (fr : SameOutside regs m v) : Resident B score k c v := by
  have wh := lay.winner.high
  have bh := lay.best.high
  have lh := lay.last.high
  apply h.keep <;> apply fr <;> rw [mem_regs] <;> omega

theorem update_row (lay : Layout W B u K) (fit : Fits K w key score) (hw : w ≤ W.width)
    (h : Input B key score m) (idx : m 20 = (i.val : ℤ)) (one : m 23 = 1)
    (old : Resident B score (key i) c m) :
    Costed W updateRow m 30 (rowWrites B (key i))
      (Resident B score (key i) (some (revise score i c))) := by
  have wh := lay.winner.high
  have bh := lay.best.high
  have lh := lay.last.high
  have hk := fit.keyLt i
  have lw := lay.lw
  have lb := lay.lb
  unfold apart at lw lb
  refine Costed.mono ?_ (writes_update B (key i)) (le_refl 30) (fun _ _ x => x)
  apply (key_run lay fit h idx).seq (j := 7+(10+11))
  intro s fs word
  have data := key_frame lay h fs
  have id := (fs 20 (by simp)).trans idx
  have unit := (fs 23 (by simp)).trans one
  have resident := Resident.low lay old (fs.mono (by simp [mem_regs]))
  apply (stamp_run lay fit hw data id unit word resident.last).seq (j := 10+11)
  rintro v fv ⟨cur, seen, flag, last⟩
  have low (j : ℕ) (hj : j < 25 ∨ 30 ≤ j ∧ j ≤ 256) : v j = s j :=
    fv _ (by rw [stampWrites, Finset.mem_insert, mem_rg]; omega)
  have pair : PairAt B score (key i) v c := by
    apply resident.pair.keep <;> apply fv <;> rw [stampWrites, Finset.mem_insert, mem_rg] <;> omega
  have win := (low 214 (by decide)).trans data.args.winner
  have best := (low 215 (by decide)).trans data.args.best
  have keyV := (low 24 (by decide)).trans word
  have idV := (low 20 (by decide)).trans id
  apply (compareOld_run lay fit hw best keyV cur seen flag pair).seq (j := 11)
  intro z fz diffWord
  have pair' : PairAt B score (key i) z c := by
    apply pair.keep <;> apply fz <;>
      simp only [cmpWrites, Finset.mem_insert, Finset.mem_singleton] <;> omega
  apply (replaceBest_run lay fit hw ((fz 214 (by decide)).trans win)
    ((fz 215 (by decide)).trans best) ((fz 20 (by decide)).trans idV)
    ((fz 24 (by decide)).trans keyV) ((fz 25 (by decide)).trans cur) diffWord pair').result
  intro y fy installed
  refine ⟨?_, installed⟩
  rw [revise_stamp]
  exact ((fz.union_trans fy) _ (by
    simp only [cmpWrites, pairWrites, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    omega)).trans last

#print axioms update_row

end CVPRelease.WinnerRAM
