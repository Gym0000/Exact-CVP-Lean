import ExactCVP.ReleaseRouteBatchSetup

/-! # Chronological paths and original rows

The decoder samples only routing digits. Each chronological occurrence
keeps its own coefficient vector, including when some rows are equal.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.RouteBatch
open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.PairStream
open Edge (ExactRun)

namespace Batch
variable (a : Batch)

def records (t : a.Tape) : List (Record a.N Unit) :=
  Front.readList (Front.readRecord a.l (fun _ : Front.Bits 0 => ()) a.j) a.u t

theorem records_length (t : a.Tape) : (a.records t).length = a.u :=
  Front.readList_length ..

def record (t : a.Tape) (i : Fin a.u) : Record a.N Unit :=
  (a.records t).get ⟨i.val, (a.records_length t).symm ▸ i.isLt⟩

def route (t : a.Tape) (i : Fin a.u) : ℕ := RouteWord.route (a.record t i)

def item (t : a.Tape) (i : Fin a.u) : RouteLayer.Item a.N a.n :=
  ⟨(a.record t i).rootDigit, (a.record t i).inner, a.X i⟩

def source (t : a.Tape) : LayerInit.Source :=
  ⟨a.d, a.m, a.j, a.u, a.X, a.M, a.route t, a.src, a.mat, a.paths, a.free, a.N⟩

noncomputable def result (t : a.Tape) : List (Vec a.n) :=
  (outputs (RouteKey.rowRules a.M (Shear.order a.d a.m)) (List.ofFn (a.item t))).take a.B

theorem record_order (t : a.Tape) : List.ofFn (a.record t) = a.records t := by
  apply List.ext_getElem
  · rw [List.length_ofFn, records_length]
  intro i h₁ h₂
  rw [List.getElem_ofFn]
  rfl

theorem route_order (t : a.Tape) :
    List.ofFn (a.route t) = (a.records t).map RouteWord.route := by
  rw [← a.record_order t, List.map_ofFn]
  rfl

theorem row_order (t : a.Tape) : (List.ofFn (a.item t)).map Record.value = List.ofFn a.X := by
  rw [List.map_ofFn]
  rfl

theorem packed (t : a.Tape) :
    PeelRAM.rows (a.source t) = (List.ofFn (a.item t)).map RouteLayer.pack := by
  rw [List.map_ofFn]
  rfl

private theorem comes_from {α : Type} {b : ℕ} (f : Front.Bits b → α)
    (u : ℕ) (t : Front.Bits (b*u)) (x : α) (hx : x ∈ Front.readList f u t) :
    ∃ y, x = f y := by
  induction u with
  | zero => simp [Front.readList] at hx
  | succ u ih =>
    rw [Front.readList, List.mem_cons] at hx
    exact hx.elim (fun eq => ⟨_,eq⟩) (fun h => ih _ h)

theorem seed (t : a.Tape) (i : Fin a.u) :
    ∃ y, a.record t i = Front.readRecord a.l (fun _ : Front.Bits 0 => ()) a.j y :=
  comes_from _ _ t _ (List.get_mem (a.records t) _)

theorem depth (t : a.Tape) : ∀ x ∈ List.ofFn (a.item t), x.inner.length = a.j := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  change (a.record t i).inner.length = _
  obtain ⟨y,eq⟩ := a.seed t i
  rw [eq]
  exact RouteTape.inner_length _ y

theorem route_size (t : a.Tape) (i : Fin a.u) : (a.route t i).size ≤ a.stride := by
  obtain ⟨y,eq⟩ := a.seed t i
  rw [route, eq, stride_eq]
  exact RouteTape.route_size _ y

theorem groups_size : a.N.size = a.l+1 := PackRows.scale_width a.l

theorem online_eq (t : a.Tape) : PeelRAM.answer (a.source t) a.B = a.result t :=
  PeelRAM.chronological a.B _ (a.packed t) (a.depth t)

end Batch

variable {a : Batch} {m : Mem} {t : a.Tape}

theorem Valid.free (h : Valid a) : 258 ≤ a.free := by
  have := h.high
  unfold Batch.free Batch.marks Batch.paths
  omega

theorem Valid.source (h : Valid a) (t : a.Tape) : LayerInit.Valid (a.source t) := by
  have old : a.p ≤ a.free := by unfold Batch.free Batch.marks Batch.paths; omega
  exact ⟨h.srcHigh, h.matHigh, h.layout.paths, h.srcEnd.trans old,
    h.matEnd.trans old, Nat.le_add_right a.marks a.u, Nat.two_pow_pos a.l⟩

/-- Read only the published count, path base and contiguous words. -/
def readback (m : Mem) : List ℕ :=
  List.ofFn fun i : Fin (m 103).toNat => (m ((m 106).toNat+i.val)).toNat

theorem readback_eq (e : LayerInit.Input (a.source t) m) :
    readback m = (a.records t).map RouteWord.route := by
  rw [← a.route_order, readback, e.rows, e.paths, Int.toNat_natCast, Int.toNat_natCast]
  apply congrArg List.ofFn
  funext i
  exact congrArg Int.toNat (e.resident.paths i) |>.trans (Int.toNat_natCast _)

#print axioms Batch.records_length
#print axioms Batch.record_order
#print axioms Batch.route_order
#print axioms Batch.row_order
#print axioms Batch.packed
#print axioms Batch.seed
#print axioms Batch.route_size
#print axioms Batch.groups_size
#print axioms Valid.free
#print axioms Valid.source
#print axioms Batch.source
#print axioms Batch.depth
#print axioms Batch.online_eq
#print axioms readback
#print axioms readback_eq

end CVPRelease.RouteBatch
