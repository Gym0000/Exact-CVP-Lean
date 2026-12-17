import ExactCVP.ReleaseListHeadersCopy

/-! # The direct return and the paid walk to a warm denominator -/
namespace CVPRelease.ListHeaders

open LinftySVP.Algorithm (Memory bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open WarmClear (scoreBase gramBase scaleAt)
open Edge (ExactRun)

variable {v : Variant} {a : Args} {d : View} {m n : ℕ} {s u : Memory}

theorem Copied.keep (h : Copied m n a s) (fr : SameOutside warmWrites s u) : Copied m n a u :=
  ⟨(fr _ (by decide)).trans h.free, (fr _ (by decide)).trans h.rows,
   (fr _ (by decide)).trans h.cols, (fr _ (by decide)).trans h.wire,
   (fr _ (by decide)).trans h.moves, (fr _ (by decide)).trans h.count,
   (fr _ (by decide)).trans h.split, (fr _ (by decide)).trans h.exponent,
   (fr _ (by decide)).trans h.x, (fr _ (by decide)).trans h.y, (fr _ (by decide)).trans h.b,
   (fr _ (by decide)).trans h.q, (fr _ (by decide)).trans h.cache⟩

theorem word {i : ℕ} (h : i.size ≤ width m n a d) :
    addressBits i ≤ ((window m n a d).env 0).width :=
  h.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))

theorem direct_exact (h : Start m n a s) (input : Direct a d s) (high : 265 ≤ a.F) :
    ∃ u, ExactRun (window m n a d) (block directOps) s u 4 directWrites ∧ Header m n a d u := by
  let W := window m n a d
  have low : 257 < W.hi := by change 257 < a.F; omega
  have ct : bits (s 222) ≤ (W.env 0).width := by
    rw [input.target]; exact word (i := d.target) (by unfold width; omega)
  have cc : bits (s 226) ≤ (W.env 0).width := by
    rw [input.columns]; exact word (i := d.columns) (by unfold width; omega)
  have cd : bits (s 220) ≤ (W.env 0).width := by
    rw [input.scale]; exact word (i := d.D) (by unfold width; omega)
  have ok : safeBlock W directOps s := by
    simp [directOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands, memoryAddresses,
      Finsupp.update_apply, ct, cc, cd, h.zero]
    omega
  have dst : writesIn directWrites directOps s := by
    simp [directOps, directWrites, writesIn, Named.Op.lower, writeAddress]
  have path := ExactRun.ofBlock _ ok dst
  refine ⟨_, path, h.copied.keep (path.frame.mono (by decide)),
    (path.frame _ (by decide)).trans (h.base.trans (congrArg Nat.cast input.matrix)), ?_, ?_, ?_, ?_⟩
  all_goals simp [evalBlock, directOps, Named.Op.lower, eval, Finsupp.update_apply,
    h.zero, input.target, input.columns, input.scale]

/-- This breakpoint is the actual memory before the unique indirect read. -/
structure Located (m n : ℕ) (a : Args) (s : Memory) : Prop where
  matrix : s 181 = (scoreBase a.base m n : ℤ)
  target : s 182 = ((scoreBase a.base m n + m*n : ℕ) : ℤ)
  columns : s 162 = (gramBase a.base m n : ℤ)
  address : s 23 = (scaleAt a.base m n : ℤ)

theorem pointer_exact (h : Start m n a s) (input : Warm m n a d s) :
    ∃ u, ExactRun (window m n a d) (block pointerOps) s u 7 pointerWrites ∧ Located m n a u := by
  let W := window m n a d
  have low := input.low
  have cap : scaleAt a.base m n < W.hi := input.room
  unfold scaleAt gramBase scoreBase at cap
  have wm : bits (s 160) ≤ (W.env 0).width := by
    rw [h.copied.rows]; exact address_word (i := m) (by omega)
  have wn : bits (s 161) ≤ (W.env 0).width := by
    rw [h.copied.cols]; exact word (i := n) (by unfold width copyWidth; omega)
  have wb : bits (s 181) ≤ (W.env 0).width := by
    rw [h.base]; exact address_word (i := a.base) (by omega)
  let r := s 160 * s 161
  let l := r + s 160
  let x := s 181 + (l+l)
  have hr : r = ((m*n : ℕ) : ℤ) := by simp [r, h.copied.rows, h.copied.cols]
  have hl : l = ((m*n+m : ℕ) : ℤ) := by rw [show l = r + s 160 from rfl, hr, h.copied.rows, Nat.cast_add]
  have hx : x = (scoreBase a.base m n : ℤ) := by
    simp only [x, h.base, hl, scoreBase, two_mul, Nat.cast_add]
  have wr : bits r ≤ (W.env 0).width := by rw [hr]; exact address_word (by omega)
  have wl : bits l ≤ (W.env 0).width := by rw [hl]; exact address_word (by omega)
  have wd : bits (l+l) ≤ (W.env 0).width := by
    rw [hl, ← Nat.cast_add]; exact address_word (by omega)
  have wx : bits x ≤ (W.env 0).width := by
    rw [hx]; exact address_word (by unfold scoreBase; omega)
  have wg : bits (x+l) ≤ (W.env 0).width := by
    rw [hx, hl, ← Nat.cast_add]; exact address_word (by unfold scoreBase; omega)
  dsimp only [x, l, r] at wr wl wd wx wg
  have ok : safeBlock W pointerOps s := by
    simp [pointerOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands, memoryAddresses,
      Finsupp.update_apply, wm, wn, wb, wr, wl, wd, wx, wg]
    omega
  have dst : writesIn pointerWrites pointerOps s := by
    simp [pointerOps, pointerWrites, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ ok dst, ?_, ?_, ?_, ?_⟩
  all_goals simp [pointerOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    h.copied.rows, h.copied.cols, h.base, scaleAt, gramBase, scoreBase, two_mul]

theorem load_exact (loc : Located m n a s) (zero : s 20 = 0) (input : Warm m n a d s) :
    ∃ u, ExactRun (window m n a d) (block loadOps) s u 2 loadWrites ∧
      u 163 = (d.D : ℤ) ∧ u 185 = (d.D : ℤ) := by
  let W := window m n a d
  have lo : 257 ≤ scaleAt a.base m n := by
    have := input.low
    unfold scaleAt gramBase scoreBase
    omega
  have hi : scaleAt a.base m n < W.hi := input.room
  have idx : (s 23).toNat = scaleAt a.base m n := by rw [loc.address, Int.toNat_natCast]
  have wa : bits (s 23) ≤ (W.env 0).width := by rw [loc.address]; exact address_word hi.le
  have wd : bits (s (scaleAt a.base m n)) ≤ (W.env 0).width := by
    rw [input.scale]; exact word (i := d.D) (by unfold width; omega)
  have ok : safeBlock W loadOps s := by
    simp [loadOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands, memoryAddresses,
      Finsupp.update_apply, wa, wd, idx, zero, hi]
    omega
  have dst : writesIn loadWrites loadOps s := by
    simp [loadOps, loadWrites, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ ok dst, ?_, ?_⟩ <;>
    simp [loadOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, zero, idx, input.scale]

theorem warm_exact (h : Start m n a s) (input : Warm m n a d s) :
    ∃ u, ExactRun (window m n a d) (.seq (block pointerOps) (block loadOps)) s u 9 warmWrites ∧
      Header m n a d u ∧ u 23 = (scaleAt a.base m n : ℤ) := by
  obtain ⟨t, p, loc⟩ := pointer_exact h input
  have lo := input.low
  have unchanged : t (scaleAt a.base m n) = s (scaleAt a.base m n) := by
    apply p.frame
    simp only [pointerWrites, Finset.mem_insert, Finset.mem_singleton, scaleAt, gramBase, scoreBase]
    omega
  have kept : Warm m n a d t :=
    ⟨lo, input.room, unchanged.trans input.scale, input.layout⟩
  obtain ⟨u, q, first, second⟩ := load_exact loc ((p.frame _ (by decide)).trans h.zero) kept
  have path := (p.enlarge (Finset.subset_union_left (s₂ := loadWrites))).seq
    (q.enlarge Finset.subset_union_right)
  refine ⟨u, path, ⟨h.copied.keep path.frame, ?_, ?_, ?_, first, second⟩,
    (q.frame _ (by decide)).trans loc.address⟩
  · rw [input.layout]; exact (q.frame _ (by decide)).trans loc.matrix
  · rw [input.layout]; exact (q.frame _ (by decide)).trans loc.target
  · rw [input.layout]; exact (q.frame _ (by decide)).trans loc.columns

/-- The effective address remains available for checking the provenance of D. -/
def Loaded (v : Variant) (m n : ℕ) (a : Args) (s u : Memory) : Prop :=
  match v with
  | .direct => u 163 = s 220
  | .left | .right => u 23 = (scaleAt a.base m n : ℤ) ∧ u 163 = s (u 23).toNat

theorem exact_run (h : Input v m n a d s) :
    ∃ u, ExactRun (window m n a d) (text v) s u (ticks v) (writes v) ∧
      Header m n a d u ∧ Loaded v m n a s u := by
  obtain ⟨t, c, start⟩ := copy_exact d h.ports h.high
  have old := h.source
  have src := old.keep c.frame
  cases v
  · obtain ⟨u, q, out⟩ := direct_exact start src h.high
    change Direct a d s at old
    exact ⟨u, (c.enlarge Finset.subset_union_left).seq (q.enlarge Finset.subset_union_right),
      out, out.gramScale.trans old.scale.symm⟩
  all_goals
    obtain ⟨u, q, out, addr⟩ := warm_exact start src
    change Warm m n a d s at old
    exact ⟨u, (c.enlarge Finset.subset_union_left).seq (q.enlarge Finset.subset_union_right),
      out, addr, by rw [addr, Int.toNat_natCast, out.gramScale, old.scale]⟩

theorem runs (h : Input v m n a d s) :
    Runs (window m n a d) (text v) s (ticks v) (writes v)
      (fun u => Header m n a d u ∧ Loaded v m n a s u) ∧
    PrefixIn (text v) s (ticks v) (writes v) := by
  obtain ⟨_, path, out⟩ := exact_run h
  exact ⟨path.runs out, path.writes⟩

#print axioms directOps
#print axioms pointerOps
#print axioms loadOps
#print axioms direct_exact
#print axioms pointer_exact
#print axioms load_exact
#print axioms warm_exact
#print axioms exact_run
#print axioms runs
end CVPRelease.ListHeaders
