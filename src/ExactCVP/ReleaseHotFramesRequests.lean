import ExactCVP.ReleaseHotFramesCached

/-! # Request readback on the two sides of a cached setup -/
namespace CVPRelease.HotFrames

open LinftySVP.Algorithm (Program State Memory run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open TurnStack
open Spill (Reg Checked)
open Spec (Coeff)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)
open scoped RSA.Machine.Primitives

open Spec (Basis)
open ActualTags (queries bitLift)
open HotSetup (Ready shift)
open GridArgs (hotRows hotCall ratioAt ratioAt_eq)
open WarmClear (readBasis readTarget)

variable {m n F G U q p b : ℕ} {tag : Coeff n} {s u : Memory} {xs us : Rows n}
    {A : Basis m n} {y : Fin m → ℚ} {w : TapeRAM.Tape n} {x z : State}

/-- The movement table, its descriptor, and the two saved pairs all survive
at the slot entry. No equality at 156 or 157 is needed. -/
structure Arguments {n : ℕ} (p D m : ℕ) (us : Rows n) (s u : Memory) : Prop where
  moves : HotSetup.Rows p D m us u
  source : hotRows n u = hotRows n s
  depth : u 120 = s 120
  table : u 123 = s 123
  forest : u 126 = s 126
  cold : ratioAt u 152 = ratioAt s 152
  hot : ratioAt u 154 = ratioAt s 154

theorem arguments {D : ℕ} (lo : 265 ≤ p) (le : F ≤ D) (rows : HotSetup.Rows p F m us s)
    (prior : ∀ i, 265 ≤ i → i < F → u i = s i)
    (bank : ∀ i ∈ left.bank, i ≠ 158 → u i = s i) : Arguments p D m us s u := by
  have high : 265 ≤ CanonRows.nextFree p m n := by
    unfold CanonRows.nextFree CanonRows.zeros CanonRows.target CanonRows.score
    omega
  have data : Edge.TableAt u (CanonRows.nextFree p m n) us.get := by
    intro j r
    have := Edge.flat_bound j r
    have := rows.room
    exact (prior _ (by omega) (by omega)).trans (rows.data j r)
  have base := (bank 224 (by decide) (by decide)).trans rows.base
  have count := (bank 105 (by decide) (by decide)).trans rows.count
  refine ⟨⟨rows.high, rows.room.trans le, base, count, data⟩, ?_,
    bank _ (by decide) (by decide), bank _ (by decide) (by decide),
    bank _ (by decide) (by decide), ?_, ?_⟩
  · rw [hotRows, hotRows, base, count, rows.base, rows.count, Int.toNat_natCast,
      Int.toNat_natCast, read_table data, read_table rows.data]
  · rw [ratioAt_eq, ratioAt_eq, bank 152 (by decide) (by decide),
      bank (152+1) (by decide) (by decide)]
  · rw [ratioAt_eq, ratioAt_eq, bank 154 (by decide) (by decide),
      bank (154+1) (by decide) (by decide)]

theorem LeftStart.args (start : LeftStart m F q tag s u) (lo : 265 ≤ p)
    (rows : HotSetup.Rows p F m us s) : Arguments p (F+18) m us s u := by
  refine arguments lo (by omega) rows start.prior ?_
  intro i hi ne
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hi
  have away := left_legal.valid.away hr
  rw [mem_control] at away
  exact start.unchanged _ (by omega) (by omega) (by omega) ne (by omega) (by omega)

theorem RightStart.args (start : RightStart m F G q tag s xs u) (lo : 265 ≤ p)
    (rows : HotSetup.Rows p F m us s) : Arguments p (G+8) m us s u := by
  have := start.first.low
  have := start.first.room
  exact arguments lo (by omega) rows start.stock.prior start.bank

/-- A request using the field pointer and scalar arguments found on site. -/
noncomputable def request (field m n : ℕ) (u : Memory) (δ scale : ℚ) : PMF (Rows n) :=
  hotCall (readBasis u (u field).toNat m n) (readTarget u (u field).toNat m n)
    RecPlan.fair u δ scale

theorem request_eq {D field cache f c : ℕ}
    (data : InstanceAt field cache f c b A y u) (args : Arguments p D m us s u)
    (δ scale : ℚ) :
    request field m n u δ scale = hotCall A y RecPlan.fair s δ scale := by
  rw [request, data.side.basis, data.side.query, hotCall, hotCall, args.depth, args.table,
    args.forest, args.source]

theorem LeftStart.request_eq
    (start : LeftStart m (HotSetup.finish U m n) (shift U m n) (bitLift w) z.mem u)
    (ready : Ready true x p U b A y w z) (rows : HotSetup.Rows p U m us x.mem)
    (δ scale : ℚ) :
    request 219 m n u δ scale = hotCall A (queries A y w).1 RecPlan.fair x.mem δ scale := by
  have args := start.args ready.again.high (rows.keep ready.toReturned)
  exact (HotFrames.request_eq (start.cached ready) args δ scale).trans
    (ready.toReturned.hot rows _ RecPlan.fair δ scale)

theorem RightStart.request_eq
    (start : RightStart m (HotSetup.finish U m n) G (shift U m n) (bitLift w) z.mem xs u)
    (ready : Ready true x p U b A y w z) (rows : HotSetup.Rows p U m us x.mem)
    (δ scale : ℚ) :
    request 232 m n u δ scale = hotCall A (queries A y w).2 RecPlan.fair x.mem δ scale := by
  have args := start.args ready.again.high (rows.keep ready.toReturned)
  exact (HotFrames.request_eq (start.cached ready) args δ scale).trans
    (ready.toReturned.hot rows _ RecPlan.fair δ scale)

#print axioms arguments
#print axioms LeftStart.args
#print axioms RightStart.args
#print axioms LeftStart.request_eq
#print axioms RightStart.request_eq

end CVPRelease.HotFrames
