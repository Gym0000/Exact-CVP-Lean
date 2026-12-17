import ExactCVP.ReleaseAppendRootsRows

/-!
# Instantiating the collector at the live peel return

Only the occupied part of the reservation has to fit. An a priori
reservation of B further rows suffices, as does a tighter one whenever
the actual list is shorter. The free pointer bounds the source, even
when both output regions of the peel have length zero.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.AppendRoots
open CVP.IntegerAveraging
open LayerInit (Source Valid)
open EmitPairs (Trace forward)
open Edge (Log ExactRun loopLog)
open Chunks (Access blockLog indirect)
open PeelRAM (answer dest routes firstFree bottom)

variable {a : Source} {B base left old pc k j q : ℕ} {xs : List (Vec a.n)}
  {m v : Mem} {P : Image} {s z y : CPU}

noncomputable def words (a : Source) (B : ℕ) := (answer a B).length*a.n

noncomputable def window (a : Source) (B old left : ℕ) : Window :=
  ⟨258,firstFree a B,a.table.coeffBits + old.size + (left+1).size,by decide⟩

noncomputable def footprint (a : Source) (B base : ℕ) (xs : List (Vec a.n)) :=
  writes (cursor base xs) (words a B)

/-- The reservation is entirely before the peel's new allocation. -/
def RoomFor (a : Source) (B base : ℕ) (xs : List (Vec a.n)) : Prop :=
  cursor base xs + words a B ≤ a.p

theorem RoomFor.of_quota (h : cursor base xs+B*a.n ≤ a.p) : RoomFor a B base xs :=
  (Nat.add_le_add_left (Nat.mul_le_mul_right a.n (PeelRAM.answer_le a B)) _).trans h

theorem RoomFor.prior (h : RoomFor a B base xs) : cursor base xs ≤ a.p :=
  (Nat.le_add_right ..).trans h

theorem RoomFor.endPtr (h : RoomFor a B base xs) : cursor base (xs++answer a B) ≤ a.p := by
  rw [cursor_append]
  exact h

theorem bounds (a : Source) (B : ℕ) :
    a.p ≤ dest a B ∧ dest a B + words a B ≤ routes a B ∧
      routes a B + (answer a B).length ≤ firstFree a B ∧ a.n ≤ firstFree a B := by
  have start : (bottom a).p ≤ dest a B := by
    simp only [dest,Source.top,Source.buffers,Source.table]
    omega
  have r : routes a B = dest a B + B*a.n := by rw [← PeelRAM.bottom_dim a]; rfl
  have f : firstFree a B = routes a B+B := rfl
  have len := PeelRAM.answer_le a B
  exact ⟨(PeelRAM.descend_ptr ..).trans start,
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _).trans r.ge,
    (Nat.add_le_add_left len _).trans f.ge,by rw [PeelRAM.free_eq]; omega⟩

theorem arguments (o : PeelRAM.Output a B m) (c : Controller base (left+1) xs m) :
    Args a.n (dest a B) (answer a B).length base xs.length left m :=
  ⟨⟨(bottom a).d,(bottom a).m,(PeelRAM.bottom_dim a).symm,o.header.input.dim,
    o.header.input.cols⟩,o.base,o.count,c.ptr,c.stored,c.remaining⟩

theorem room (c : Controller base (left+1) xs m) (h : RoomFor a B base xs) :
    Room (window a B xs.length left) a.n (dest a B) (answer a B).length base xs.length left := by
  obtain ⟨start,mid,last,stride⟩ := bounds a B
  refine ⟨⟨c.high.trans_le (Nat.le_add_right ..),le_trans h start,?_⟩,stride,
    (Nat.le_add_left ..).trans last,?_,?_⟩
  · exact mid.trans ((Nat.le_add_right ..).trans last)
  all_goals simp only [window]; omega

theorem source_fits (o : PeelRAM.Output a B m) (old left : ℕ) :
    Edge.RegionFits m (dest a B) (words a B) (window a B old left).width := by
  have fit := o.fit
  rw [o.base,o.count,Int.toNat_natCast,Int.toNat_natCast] at fit
  intro i hi
  exact (fit i hi).trans (by simp only [window]; omega)

/-- Descriptive fields and the separate peel table remain available. -/
structure Result (a : Source) (B base left : ℕ) (xs : List (Vec a.n)) (m v : Mem) : Prop
    extends Appended (dest a B) base left xs (answer a B) m v where
  source : WordsAt v (dest a B) (cw (answer a B))
  fromReg : v 110 = (dest a B : ℤ)
  routeReg : v 111 = (routes a B : ℤ)
  free : v 115 = (firstFree a B : ℤ)
  quota : v 116 = (B : ℤ)
  actual : v 212 = ((answer a B).length : ℤ)
  unused : v 204 = ((B-(answer a B).length : ℕ) : ℤ)

theorem result (o : PeelRAM.Output a B m) (c : Controller base (left+1) xs m)
    (h : RoomFor a B base xs) (r : Appended (dest a B) base left xs (answer a B) m v) :
    Result a B base left xs m v := by
  have high : 256 < cursor base xs := c.high.trans_le (Nat.le_add_right ..)
  have same (q : ℕ) (l : 100 ≤ q) (u : q ≤ 212) (ne : q ≠ 117 ∧ q ≠ 119) : v q = m q :=
    bank high r.frame (by omega) (by omega) ne.1 ne.2
  have src := (bounds a B).1
  have stop : cursor base xs + words a B ≤ dest a B := le_trans h src
  refine ⟨r,?_,(same 110 (by decide) (by decide) (by decide)).trans o.base,
    (same 111 (by decide) (by decide) (by decide)).trans o.pathBase,
    (same 115 (by decide) (by decide) (by decide)).trans o.free,
    (same 116 (by decide) (by decide) (by decide)).trans o.total,
    (same 212 (by decide) (by decide) (by decide)).trans o.count,
    (same 204 (by decide) (by decide) (by decide)).trans o.left⟩
  intro i
  exact (outside r.frame (by omega) (.inr (stop.trans (Nat.le_add_right ..)))).trans (o.words i)

/-- Exact composable certificate for the supplied output memory. -/
theorem collect (o : PeelRAM.Output a B m) (c : Controller base (left+1) xs m)
    (h : RoomFor a B base xs) :
    ∃ v, Trace (window a B xs.length left) program m v (ticks (words a B))
        (footprint a B base xs) (schedule (dest a B) (cursor base xs) (words a B) m) ∧
      Result a B base left xs m v := by
  obtain ⟨v,path,copy⟩ := trace_exact (arguments o c) (room c h) (source_fits o _ _)
  exact ⟨v,path,result o c h (append c o.words copy path.frame)⟩

theorem run (o : PeelRAM.Output a B m) (c : Controller base (left+1) xs m)
    (h : RoomFor a B base xs) :
    Runs (window a B xs.length left) program m (ticks (words a B)) (footprint a B base xs)
      (Result a B base left xs m) := by
  obtain ⟨_,path,post⟩ := collect o c h
  exact path.toExactRun.runs post

theorem Result.online (r : Result a B base left xs m v)
    (records : List (RouteLayer.Item a.N a.n)) (packed : PeelRAM.rows a = records.map RouteLayer.pack)
    (depth : ∀ x ∈ records, x.inner.length = a.j) :
    let ys := (CVP.PairStream.outputs (RouteKey.rowRules a.M (Shear.order a.d a.m)) records).take B
    Controller base left (xs++ys) v ∧ readback a.n v = xs++ys ∧
      WordsAt v (cursor base xs) (cw ys) ∧ v 212 = (ys.length : ℤ) := by
  dsimp only
  rw [← PeelRAM.chronological B records packed depth]
  exact ⟨r.controller,r.controller.read,r.fresh,r.actual⟩

#print axioms RoomFor.prior
#print axioms RoomFor.endPtr
#print axioms bounds
#print axioms RoomFor.of_quota
#print axioms arguments
#print axioms room
#print axioms source_fits
#print axioms result
#print axioms collect
#print axioms run
#print axioms Result.online

end CVPRelease.AppendRoots
