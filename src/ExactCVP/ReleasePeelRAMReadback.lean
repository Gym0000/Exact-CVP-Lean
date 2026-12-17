import ExactCVP.ReleasePeelRAMCapacity

/-! # Reading a complete vector list from the two return registers -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.PeelRAM
open LayerInit (Source Valid nextSource)

open CVP.IntegerAveraging

/-- Logical observation of the returned memory, indexed only by stride,
published base and published count. A zero stride retains multiplicity. -/
def readback (n : ℕ) (v : Mem) : List (Vec n) :=
  List.ofFn (Edge.tableView v (v 110).toNat (v 212).toNat n)

variable {a : Source} {B : ℕ} {v : Mem}

theorem Output.readback_eq (o : Output a B v) : readback a.n v = answer a B := by
  rw [readback,o.count,Int.toNat_natCast]
  have rows : Edge.tableView v (v 110).toNat (answer a B).length a.n = (answer a B).get :=
    funext fun i => funext fun j => o.lookup.2 i j
  rw [rows,List.ofFn_get]

theorem Output.range (o : Output a B v) :
    a.p ≤ (v 110).toNat ∧
    (v 110).toNat + (v 212).toNat*a.n ≤ (v 111).toNat ∧
    (v 111).toNat + (v 212).toNat ≤ (v 115).toNat ∧
    (v 115).toNat ≤ ceiling a B := by
  have start : (bottom a).p ≤ dest a B := by
    simp only [dest,Source.top,Source.buffers,Source.table]
    omega
  have endX : routes a B = dest a B + B*a.n := by rw [← bottom_dim a]; rfl
  have endR : firstFree a B = routes a B+B := rfl
  rw [o.base,o.pathBase,o.free,o.count]
  simp only [Int.toNat_natCast]
  have le := answer_le a B
  exact ⟨(descend_ptr ..).trans start,
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _).trans endX.ge,
    (Nat.add_le_add_left le _).trans endR.ge,free_le ..⟩

private theorem last_fits (t : RouteKeysRAM.Table) (level : t.j = 0) (B : ℕ) :
    ∀ x ∈ LayerJoin.last t B, Edge.Fits t.coeffBits x := by
  rw [LayerJoin.last_eq t B level]
  intro x hx
  obtain ⟨h,_,rfl⟩ := List.mem_map.mp hx
  have fit : EmitPairs.Widths t.coeffBits t.pathBits t.X t.R := ⟨t.fits_coeff,t.path_bound⟩
  exact (fit.outputs (t := h) 2).1

/-- Every signed coefficient, even after all the successive midpoint
operations, fits the initial maximum magnitude width. -/
theorem answer_fits (a : Source) (B : ℕ) :
    ∀ x ∈ answer a B, Edge.Fits a.table.coeffBits x := by
  induction level : a.j generalizing a with
  | zero =>
    rw [answer_zero level]
    exact last_fits a.table level B
  | succ j ih =>
    rw [answer_step level]
    intro x hx i
    have rest := ih (nextSource a) (by rw [next_level,level,Nat.add_sub_cancel])
    exact (rest x hx i).trans (next_widths a).1

theorem Output.fit (o : Output a B v) :
    Edge.RegionFits v (v 110).toNat ((v 212).toNat*a.n) a.table.coeffBits := by
  rw [o.base,o.count,Int.toNat_natCast,Int.toNat_natCast]
  intro k hk
  let i : Fin ((answer a B).length * a.n) := ⟨k,hk⟩
  have eq := o.read i.divNat i.modNat
  rw [Nat.add_assoc,Edge.flat_index] at eq
  exact (congrArg mag eq).trans_le (answer_fits a B _ (List.get_mem ..) _)

theorem Output.online_readback (o : Output a B v) (xs : List (RouteLayer.Item a.N a.n))
    (packed : rows a = xs.map RouteLayer.pack) (depth : ∀ x ∈ xs, x.inner.length = a.j) :
    readback a.n v = (CVP.PairStream.outputs (RouteKey.rowRules a.M (Shear.order a.d a.m)) xs).take B :=
  o.readback_eq.trans (chronological B xs packed depth)

#print axioms Output.readback_eq
#print axioms Output.range
#print axioms answer_fits
#print axioms Output.fit
#print axioms Output.online_readback

end CVPRelease.PeelRAM
