import ExactCVP.ReleaseListHeadersRetain

/-! # One return contract for the next root save -/
namespace CVPRelease.ListHeaders

open LinftySVP.Algorithm (Memory State Program)
open Spec (Basis Coeff)
open GridArgs (ratioAt)
open Edge (TableAt)

variable {m n : ℕ} {B : Basis m n} {t₀ t : Fin m → ℚ} {a : Args} {d : View}
  {s : Memory} {v : Variant} {P : Program} {x y : State}

/-- The raw margin numerator may be signed. -/
structure Valid (v : Variant) (a : Args) : Prop where
  x : 0 < a.x
  y : 0 < a.y
  q : 0 < a.q
  direct : v = .direct → a.b = 0 ∧ a.q = 1

/-- The move count is a length at the published pointer, even at stride zero. -/
structure Published (m n : ℕ) (a : Args) (d : View) (B : Basis m n)
    (t₀ t : Fin m → ℚ) (s : Memory) : Prop extends Header m n a d s where
  data : Readback B t₀ t s
  scale : ratioAt s 171 = (a.x : ℚ) / a.y
  margin : ratioAt s 186 = (a.b : ℚ) / a.q
  positive : 0 < s 171 ∧ 0 < s 172 ∧ 0 < s 187
  moveCount : s 184 = ((prefixRows s n).length : ℤ)
  moveData : CorrBatch.Rows s (s 183).toNat (prefixRows s n)
  frontier : 265 ≤ (s 113).toNat
  clean : Guest.Clean (s 113).toNat s

structure Delivered (v : Variant) (m n : ℕ) (a : Args) (d : View) (B : Basis m n)
    (t₀ t : Fin m → ℚ) (P : Program) (x y : State) : Prop extends certified : Placed v m n a d P x y where
  published : Published m n a d B t₀ t y.mem
  moves : prefixRows y.mem n = MoveStream.read x.mem n a.moves a.K
  raw : ratioAt y.mem 171 = ratioAt x.mem 152 ∧ ratioAt y.mem 186 = ratioAt x.mem 154
  direct : v = .direct → y.mem 186 = 0 ∧ y.mem 187 = 1

theorem deliver (h : Input v m n a d x.mem) (data : Resident a d B t₀ t x.mem)
    (mh : 257 ≤ a.moves) (valid : Valid v a) (tail : Guest.Clean a.F x.mem)
    (live : x.halted = false) (site : Guest.Placed P x.pc (code v x.pc)) :
    ∃ y, Delivered v m n a d B t₀ t P x y := by
  obtain ⟨y, r⟩ := placed h live site
  have out := r.header
  have hi : (y.mem 113).toNat = a.F := by rw [out.free, Int.toNat_natCast]
  refine ⟨y, r, ⟨out, r.readback data, out.ratios.1, out.ratios.2, ?_, ?_, ?_,
    hi.symm ▸ h.high, hi.symm ▸ r.kept.clean tail⟩, r.moves mh, ?_, ?_⟩
  · rw [out.x, out.y, out.q]
    exact ⟨Int.natCast_pos.mpr valid.x, Int.natCast_pos.mpr valid.y, valid.q⟩
  · rw [out.move_length, out.count]
  · rw [out.moves, Int.toNat_natCast]
    exact out.rowsAt
  · rw [out.ratios.1, out.ratios.2, GridArgs.ratioAt_eq, GridArgs.ratioAt_eq]
    change _ = (x.mem 152 : ℚ) / (x.mem 153 : ℚ) ∧ _ = (x.mem 154 : ℚ) / (x.mem 155 : ℚ)
    rw [h.ports.x, h.ports.y, h.ports.b, h.ports.q, Int.cast_natCast, Int.cast_natCast]
    exact ⟨rfl, rfl⟩
  · intro hv
    rw [out.b, out.q]
    exact valid.direct hv

/-- Specialization to the direct bank. The high tables may be located
independently. No condition is imposed on unused data between them. -/
theorem direct (ports : Ports .direct m n a x.mem) (extra : Direct a d x.mem)
    (data : Resident a d B t t x.mem) (mh : 257 ≤ a.moves)
    (grid : 0 < a.x ∧ 0 < a.y) (margin : a.b = 0 ∧ a.q = 1)
    (high : 265 ≤ a.F) (tail : Guest.Clean a.F x.mem) (live : x.halted = false)
    (site : Guest.Placed P x.pc (code .direct x.pc)) :
    ∃ y, Delivered .direct m n a d B t t P x y ∧ y.mem 186 = 0 ∧ y.mem 187 = 1 := by
  have valid : Valid .direct a :=
    ⟨grid.1, grid.2, by rw [margin.2]; decide, fun _ => margin⟩
  obtain ⟨y, r⟩ := deliver ⟨ports, extra, high⟩ data mh valid tail live site
  exact ⟨y, r, r.direct rfl⟩

/-- With the concrete row table, the returned length is exactly that of
the selected prefix. In particular this does not substitute the total
movement length for the direct count in 127. -/
theorem Delivered.prefix_eq (h : Delivered v m n a d B t₀ t P x y)
    {us : List (Coeff n)} (rows : TableAt x.mem a.moves us.get) (le : a.K ≤ us.length) :
    prefixRows y.mem n = us.take a.K ∧ y.mem 184 = ((us.take a.K).length : ℤ) ∧
      CorrBatch.Rows y.mem (y.mem 183).toNat (us.take a.K) := by
  have eq := h.moves.trans ((GridArgs.read_take x.mem n a.moves le).symm.trans
    (congrArg (List.take a.K) (RunArgs.read_eq rfl rows)))
  exact ⟨eq, eq ▸ h.published.moveCount, eq ▸ h.published.moveData⟩

/-- Exact first-clean status, when the caller uses the least frontier convention. -/
theorem Delivered.first (h : Delivered v m n a d B t₀ t P x y) (first : FirstClean a.F x.mem) :
    FirstClean (y.mem 113).toNat y.mem := by
  rw [h.header.free, Int.toNat_natCast]
  exact h.kept.least first

#print axioms deliver
#print axioms direct
#print axioms Delivered.prefix_eq
#print axioms Delivered.first
end CVPRelease.ListHeaders
