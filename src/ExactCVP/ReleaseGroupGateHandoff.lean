import ExactCVP.ReleaseGroupGateCall

/-! # Readback and chronological slices on the actual join -/

namespace CVPRelease.GroupGate

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Coeff)
open Edge (TableAt RowAt ExactRun)
open GroupBuild (Below)
open TileRows (hashPairs chosen)
open FlexBucket (emitted pairedIDs)

open Pilot.R.Check (positions readPairs)

variable {m n : ℕ} {D : Data m n} {a : D.Draw} {s z : Memory}

/-- Only the accepted path has group ports. In particular an empty
accepted list is distinguished by its flag from an absent list. -/
def readIDs (s : Memory) : List (ℕ × ℕ) :=
  if s 255 = 0 then readPairs s (s 224).toNat (s 221).toNat else []

/-- Decode both signed source rows through the retained builder ports. -/
def readRaw (n : ℕ) (s : Memory) : List (Twice.Pair n) :=
  let row := fun i => Edge.rowView s ((s 222).toNat+i*n) n
  (readIDs s).map fun ij => (row ij.1,row ij.2)

theorem read_pairs {r u p : ℕ} {ids : LabelMaterial.Pairs r u}
    (d : LabelMaterial.IdsAt z p ids) :
    readPairs z p r = (List.ofFn ids).map positions := by
  have atIDs : Pilot.B.PairsAt z p (List.ofFn ids) := by
    intro i
    have hi : i.val < r := by simpa using i.isLt
    simpa only [List.get_eq_getElem,List.getElem_ofFn,Nat.mul_comm 2] using d ⟨i.val,hi⟩
  simpa only [List.length_ofFn] using Pilot.R.Check.readPairs_eq atIDs

namespace Output

variable (o : Output D a z)
include o

theorem read :
    readIDs z = if D.Pass a then (FlexBucket.stable a D.xs).map positions else [] := by
  simp only [readIDs, o.decision.1]
  split
  · rename_i ok
    have e := o.input ok
    rw [e.ports.ids,e.ports.count,Int.toNat_natCast,Int.toNat_natCast,read_pairs e.ids,D.order a ok]
  · rfl

theorem raw (ok : D.Pass a) : readRaw n z = hashPairs a D.xs := by
  have e := o.input ok
  rw [readRaw,o.read,ite_eq_left ok,List.map_map,← FlexBucket.stable_map_eq_hashPairs]
  apply List.map_congr_left
  intro ij _
  have row (i : Fin D.u) : Edge.rowView z ((z 222).toNat+i.val*n) n = D.xs.get i := by
    rw [e.ports.rows,Int.toNat_natCast]
    exact funext (e.rows i)
  exact Prod.ext (row ij.1) (row ij.2)

theorem raw_or_empty :
    readRaw n z = if D.Pass a then hashPairs a D.xs else [] := by
  split
  · exact o.raw ‹_›
  · next fail => simp [readRaw,o.read,fail]

/-- The packed key function is the builder's own, with its domain
transported along the exact count equality. -/
theorem handoff (ok : D.Pass a) :
    GroupOrder.Handoff (D.plan a).sorted (D.plan a).tab (D.plan a).desc (hashPairs a D.xs)
      (GroupSlice.packed D.xs.get (D.ids a) ∘ Fin.cast (D.size a ok).symm) z :=
  (o.built ok).handoff_for (D.raw a ok) (D.size a ok).symm

theorem slice (ok : D.Pass a) (dest : GroupSlice.Destinations) (j : ℕ)
    (hj : j < (chosen (hashPairs a D.xs)).length) :
    let l := D.plan a
    let b := GroupSlice.connect l.left l.sorted l.desc dest
    let raw := hashPairs a D.xs
    GroupSlice.Slice b (chosen raw).length j (GroupSlice.offset b j z)
      (GroupSlice.positions raw (chosen raw)[j]) z :=
  GroupSlice.handoff_slice (o.handoff ok) hj

/-- On the very same memory the sort and descriptor words, signed
images, raw occurrence count, and both free pointers are available. -/
theorem published (ok : D.Pass a) :
    let l := D.plan a
    z 22 = ((chosen (hashPairs a D.xs)).length : ℤ) ∧
    z 201 = (l.sorted : ℤ) ∧ z 204 = (l.desc : ℤ) ∧ z 207 = (l.tab : ℤ) ∧
    z 210 = (m : ℤ) ∧ z 211 = (n : ℤ) ∧ z 219 = (l.right.out : ℤ) ∧
    z 220 = (D.v : ℤ) ∧ z 221 = (D.K a : ℤ) ∧
    z 224 = (D.base : ℤ) ∧ z 229 = (l.left.mid : ℤ) ∧ z 230 = (l.left.delta : ℤ) ∧
    z 247 = (D.u : ℤ) ∧ z 248 = ((D.base+2*D.K a : ℕ) : ℤ) ∧
    z 249 = (D.next a : ℤ) ∧
    TableAt z l.right.out (OtherRows.values D.C D.ys.get D.shift) ∧
    ((List.range (z 22).toNat).map (fun j => (z (l.desc+2*j+1)).toNat)).sum = D.K a := by
  have b := o.built ok
  have h := (o.input ok).ports
  have len := D.size a ok
  refine ⟨(o.handoff ok).count,b.order.slots.sorted.saved.args.dest,b.order.dest,?_,
    h.num,h.cols,?_,h.countY,h.count.trans (congrArg Nat.cast len),h.ids,
    b.material.original.mid,b.material.original.delta,h.countA,?_,?_,b.other.out,b.total.trans len⟩
  · exact b.order.slots.result.saved.table
  · exact b.other.input.args.out
  · rw [h.free,← len]; rfl
  · rw [Data.next,ite_eq_left ok]; exact b.next

theorem descriptor (ok : D.Pass a) (j : ℕ) (hj : j < (chosen (hashPairs a D.xs)).length) :
    let key := (chosen (hashPairs a D.xs))[j]
    ∃ start ids, GroupBuild.Descriptor (D.plan a) D.xs.get (D.ids a) j start ids key z ∧
      (ids.map (D.ids a)).map (GroupSlice.decode D.xs.get) =
        Twice.selectPairs (hashPairs a D.xs) key := by
  have raw := D.raw a ok
  have key : chosen (GroupSlice.records D.xs.get (D.ids a)) = chosen (hashPairs a D.xs) :=
    congrArg chosen raw
  have idx : j < (chosen (GroupSlice.records D.xs.get (D.ids a))).length := by rwa [key]
  obtain ⟨start,ids,d⟩ := (o.built ok).descriptor j idx
  have dec := d.decoded
  rw [List.getElem_of_eq key idx] at d dec
  exact ⟨start,ids,d,dec.trans (congrArg (fun r => Twice.selectPairs r
    (chosen (hashPairs a D.xs))[j]) raw)⟩

end Output

#print axioms read_pairs
#print axioms Output.read
#print axioms Output.raw_or_empty
#print axioms Output.raw
#print axioms Output.handoff
#print axioms Output.slice
#print axioms Output.published
#print axioms Output.descriptor

end CVPRelease.GroupGate
