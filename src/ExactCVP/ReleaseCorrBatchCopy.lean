import ExactCVP.ReleaseCorrBatchCode

/-! # A placed, signed, constant-space row copy -/

namespace CVPRelease.CorrBatch

open LinftySVP.Algorithm (Memory bits addressBits)
open LinftySVP.Algorithm.Structured (SameOutside Op)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt ExactRun)

variable {W : Window} {p q n j : ℕ} {x : Fin n → ℤ} {u v : Memory} {src dst : Fin 256}

/-- Both cursor registers are below the copy scratch bank. -/
structure CopyLayout (W : Window) (src dst : Fin 256) (p q n : ℕ) : Prop where
  rs : src.val < 108
  rd : dst.val < 108
  ps : 258 ≤ p
  qs : 258 ≤ q
  pe : p+n ≤ W.hi
  qe : q+n ≤ W.hi
  sep : p+n ≤ q ∨ q+n ≤ p

structure Ports (src dst : Fin 256) (p q : ℕ) (x : Fin n → ℤ) (u : Memory) : Prop where
  one : u 103 = 1
  source : u src.val = ↑p
  dest : u dst.val = ↑q
  data : RowAt u p x

theorem Ports.keep (h : Ports src dst p q x u) (lay : CopyLayout W src dst p q n)
    (fr : SameOutside (copySet q n) u v) : Ports src dst p q x v := by
  have := lay.rs
  have := lay.rd
  have := lay.ps
  have := lay.qs
  have := lay.sep
  refine ⟨(fr _ ?_).trans h.one, (fr _ ?_).trans h.source, (fr _ ?_).trans h.dest,
    fun i => (fr _ ?_).trans (h.data i)⟩ <;> rw [mem_copySet] <;> omega

/-- Coordinates from j onwards have already been written. -/
structure Copying (src dst : Fin 256) (p q : ℕ) (x : Fin n → ℤ) (j : ℕ) (u : Memory) : Prop
    extends Ports src dst p q x u where
  left : u 108 = ↑j
  done : ∀ i : Fin n, j ≤ i.val → u (q+i.val) = x i

theorem Copying.control (h : Copying src dst p q x j u) (lay : CopyLayout W src dst p q n) :
    Copying src dst p q x j (u.update ctl 1) := by
  have := lay.qs
  have ctrl : ctl ∈ copySet q n := mem_copySet.mpr (.inl (.inr rfl))
  refine ⟨h.toPorts.keep lay ((SameOutside.refl _ _).update ctrl 1), ?_, ?_⟩
  · simpa [show ctl = 256 from rfl, Finsupp.update_apply] using h.left
  · intro i hi
    rw [Finsupp.update_apply, ite_eq_right (show q+i.val ≠ ctl by change _ ≠ 256; omega)]
    exact h.done i hi

theorem copy_step (lay : CopyLayout W src dst p q n)
    (h : Copying src dst p q x (j+1) u) (hj : j < n)
    (fit : ∀ i, bits (x i) ≤ W.width) :
    ∃ v, ExactRun W (block (wordOps src dst)) u v 5 (copySet q n) ∧
      Copying src dst p q x j v := by
  let i : Fin n := ⟨j, hj⟩
  have := lay.rs
  have := lay.rd
  have := lay.ps
  have := lay.qs
  have := lay.pe
  have := lay.qe
  have a : src.val ≠ 108 := by omega
  have b : dst.val ≠ 108 := by omega
  have c : dst.val ≠ 109 := by omega
  have low (r : ℕ) (hr : r ≤ 111) : p+j ≠ r := by omega
  have ep : ((p : ℤ) + j).toNat = p+j := by omega
  have eq : ((q : ℤ) + j).toNat = q+j := by omega
  have xs : u (p+j) = x i := h.data i
  have wp : addressBits p ≤ (W.env 0).width := address_word (by omega)
  have wq : addressBits q ≤ (W.env 0).width := address_word (by omega)
  have wj : addressBits j ≤ (W.env 0).width := address_word (by omega)
  have wl : bits ((j : ℤ) + 1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have ap : bits ((p : ℤ) + j) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have aq : bits ((q : ℤ) + j) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wx := data_word (w := W) (fit i)
  have safe : safeBlock W (wordOps src dst) u := by
    simp [wordOps, safeBlock, safeOp, lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, a, b, c, h.one, h.left, h.source, h.dest,
      ep, eq, low 108 (by decide), low 109 (by decide), low 110 (by decide),
      xs, wp, wq, wj, wl, ap, aq, one, wx]
    omega
  have wr : writesIn (copySet q n) (wordOps src dst) u := by
    simp [wordOps, writesIn, lower, Op.writeAddress, Op.eval, Finsupp.update_apply,
      mem_copySet, b, c, h.one, h.left, h.dest, eq]
    omega
  have path := ExactRun.ofBlock _ safe wr
  refine ⟨_, path, h.toPorts.keep lay path.frame, ?_, ?_⟩
  · have ne : 108 ≠ q+j := by omega
    simp [wordOps, evalBlock, lower, Op.eval, Finsupp.update_apply, b, c,
      h.one, h.left, h.dest, eq, ne]
  · intro r hr
    by_cases same : r.val = j
    · obtain rfl : r = i := Fin.ext same
      change evalBlock _ u (q+j) = _
      simp [wordOps, evalBlock, lower, Op.eval, Finsupp.update_apply, a, b, c, h.one,
        h.left, h.source, h.dest, ep, eq, low 108 (by decide), low 109 (by decide),
        low 110 (by decide), xs]
    · have old := h.done r (by omega)
      simp (disch := omega) [wordOps, evalBlock, lower, Op.eval, Finsupp.update_apply,
        b, c, h.one, h.left, h.dest, eq, old, ite_eq_right]

/-- The loop takes the same number of real instructions for every signed row. -/
theorem copy_exact (lay : CopyLayout W src dst p q n) (h : Ports src dst p q x u)
    (dim : u 19 = ↑n) (fit : ∀ i, bits (x i) ≤ W.width) :
    ∃ v, ExactRun W (copyText src dst) u v (copyTicks n) (copySet q n) ∧ RowAt v q x := by
  have := lay.ps
  have := lay.pe
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wn : addressBits n ≤ (W.env 0).width := address_word (by omega)
  have safe : safeBlock W startOps u := by
    simp [startOps, safeBlock, safeOp, lower, Op.instruction, operands, memoryAddresses,
      dim, h.one, one, wn]
    omega
  have wr : writesIn (copySet q n) startOps u := by
    simp [startOps, writesIn, lower, Op.writeAddress, mem_copySet]
  have start := ExactRun.ofBlock _ safe wr
  have init : Copying src dst p q x n (evalBlock startOps u) :=
    ⟨h.keep lay start.frame, by simp [startOps, evalBlock, lower, Op.eval, dim, h.one],
      fun i hi => False.elim (by omega)⟩
  have ctrl : ctl ∈ copySet q n := mem_copySet.mpr (.inl (.inr rfl))
  obtain ⟨v, path, last, _⟩ := ExactRun.countdown (r := ⟨108, by decide⟩)
    (b := block (wordOps src dst)) (I := Copying src dst p q x) (ticks := 5)
    (by change 256 < W.hi; omega) ctrl (by omega) (fun _ _ h => h.left)
    (fun _ _ h => h.control lay) (fun _ _ hj h => copy_step lay h hj fit) init
  exact ⟨v, start.seq path, fun i => last.done i (Nat.zero_le _)⟩

theorem copy_runs (lay : CopyLayout W src dst p q n) (h : Ports src dst p q x u)
    (dim : u 19 = ↑n) (fit : ∀ i, bits (x i) ≤ W.width) :
    Runs W (copyText src dst) u (copyTicks n) (copySet q n) (fun v => RowAt v q x) := by
  obtain ⟨_, run, data⟩ := copy_exact lay h dim fit
  exact run.runs data

end CVPRelease.CorrBatch

#print axioms CVPRelease.CorrBatch.copy_exact
#print axioms CVPRelease.CorrBatch.copy_runs
