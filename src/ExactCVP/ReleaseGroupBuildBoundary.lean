import ExactCVP.ReleaseGroupBuildMemory

/-! # Empty streams and zero-length rows -/

namespace CVPRelease.GroupBuild

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (TableAt RowAt Fits FitsTable ExactRun)
open Split (IntTable)
open LabelMaterial (Pairs)
open GroupSlice (packed records)
open TileRows (chosen)

variable {x : Sources} {u r v m n w : ℕ} {s z : Memory}
  {C : Twice.Cleared m n} {A : IntTable u n} {Y : IntTable v n}
  {h : Fin n → ℤ} {p : Pairs r u}

/-- Empty pair stream with arbitrary other rows. All radix passes on
the empty stream are charged. -/
theorem no_pairs {p₀ : Pairs 0 u} (b : Space x u 0 v m n)
    (e : Entry x C A Y h p₀ s) (a : Bounds w C A Y h) :
    Runs (window x u 0 v m n w) buildText s
      (69 + 27*n + v*(25+12*n+m*(10*n+27))) (writes x 0 v m n 0)
      (fun z => z 22 = 0 ∧ z 249 = ((x.d+n+v*m : ℕ) : ℤ) ∧
        TableAt z (x.d+n) (OtherRows.values C Y h) ∧
        ∀ i, x.d+n+v*m ≤ i → z i = s i) := by
  have path := run_local b e a
  have no : groups A p₀ = 0 := by rw [groups_eq, StableLast.lastIDs_empty]; rfl
  have cost : ticks 0 v m n = 69 + 27*n + v*(25+12*n+m*(10*n+27)) := by
    rw [ticks_eq]
    ring
  rw [no, cost] at path
  apply path.result
  intro z _ done
  have cnt := done.words.1
  rw [no, Int.natCast_zero] at cnt
  have endpt := done.free
  have other := done.other.out
  simp only [space, plan, Nat.zero_mul, Nat.add_zero, Nat.zero_add] at other endpt
  rw [Nat.add_assoc x.d]
  exact ⟨cnt, endpt.1, other, endpt.2.2⟩

/-- With no coefficient columns and at least one pair, all occurrences
belong to one group, in their original order. -/
theorem zero_bits {C₀ : Twice.Cleared m 0} {X : IntTable u 0} {V : IntTable v 0}
    {h₀ : Fin 0 → ℤ} {ps : Pairs (r+1) u}
    (b : Space x u (r+1) v m 0) (e : Entry x C₀ X V h₀ ps s) (a : Bounds w C₀ X V h₀) :
    let l := plan x (r+1) v m 0
    Runs (window x u (r+1) v m 0 w) buildText s (ticks (r+1) v m 0) (writes x (r+1) v m 0 1)
      (fun z => z 22 = 1 ∧ WordsAt z l.sorted (Radix.encode (List.finRange (r+1))) ∧
        z l.desc = 0 ∧ z (l.desc+1) = ((r+1 : ℕ) : ℤ) ∧
        ∀ i, l.desc+2 ≤ i → z i = s i) := by
  have eq (i : Fin (r+1)) : packed X ps i = 0 := by
    have := GroupSlice.packed_lt X ps i
    omega
  have last := StableLast.lastIDs_constant (g := packed X ps)
    (fun i => (eq i).trans (eq _).symm)
  have one : groups X ps = 1 := by rw [groups_eq, last]; rfl
  have path := run_local b e a
  rw [one] at path
  apply path.result
  intro z _ d
  have ar := d.order.slots.original_slice (Fin.last r)
  have cnt := d.words.1
  have pairs := d.order.buffer.pairs
  have saved := d.saved.suffix
  rw [one] at saved cnt
  rw [last] at pairs
  have head := pairs 0 (by simp)
  have start := Slots.constant_home eq
  have size := Slots.constant_multiplicity eq
  simp [GroupOrder.PairAt, GroupOrder.descriptor, start, eq, size] at head
  exact ⟨by simpa using cnt, by simpa [start, Pilot.B.ids, eq] using ar,
    head.1, by simpa using head.2, saved⟩

namespace Test

/-- Test memory constructor. Only the thirteen raw scalar ports are written. -/
noncomputable def install (s : Memory) (x : Sources) (u r v m n : ℕ) : Memory :=
  let a := ((s.update 210 m).update 211 n).update 212 x.matrix
  let b := ((a.update 217 x.other).update 218 x.second).update 220 v
  let c := ((b.update 221 r).update 222 x.rows).update 223 x.shift
  let d := (c.update 224 x.ids).update 228 x.first
  (d.update 247 u).update 248 x.d

theorem installed (s : Memory) (x : Sources) (u r v m n : ℕ) :
    Ports x u r v m n (install s x u r v m n) := by
  constructor <;> simp [install, Finsupp.update_apply]

theorem high (s : Memory) (x : Sources) (u r v m n : ℕ) {i : ℕ} (hi : 256 < i) :
    install s x u r v m n i = s i := by
  have ne (j : ℕ) (hj : j ≤ 256) : i ≠ j := by omega
  simp [install, Finsupp.update_apply, ne]

def emptyBases : Sources := ⟨258,258,258,258,258,258,258,258⟩

/-- The least possible allocator value. No array words are set, and v
can even exceed the last allocated address with these empty row strides. -/
theorem empty_rows (s : Memory) (u v : ℕ) :
    Runs (window emptyBases u 0 v 0 0 0) buildText (install s emptyBases u 0 v 0 0)
      (69 + v*25) (writes emptyBases 0 v 0 0 0)
      (fun z => z 22 = 0 ∧ z 249 = 258 ∧ z 201 = 258 ∧ z 204 = 258 ∧
        z 220 = (v : ℤ) ∧ ∀ i, 256 < i → z i = s i) := by
  let D : Twice.Cleared 0 0 := ⟨0,0,0⟩
  let ps : Pairs 0 u := Fin.elim0
  have b : Space emptyBases u 0 v 0 0 := by
    refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      constructor <;> simp [emptyBases]
  have e : Entry emptyBases D (0 : IntTable u 0) (0 : IntTable v 0) 0 ps
      (install s emptyBases u 0 v 0 0) :=
    ⟨installed .., fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun _ j => Fin.elim0 j, fun _ j => Fin.elim0 j, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have a : Bounds 0 D (0 : IntTable u 0) (0 : IntTable v 0) 0 :=
    ⟨⟨fun _ j => Fin.elim0 j, fun j => Fin.elim0 j, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
      fun _ j => Fin.elim0 j, fun i => Fin.elim0 i⟩
  have path := run_local b e a
  have cost : ticks 0 v 0 0 = 69 + v*25 := by rw [ticks_eq]; ring
  have no : groups (0 : IntTable u 0) ps = 0 := by rw [groups_eq, StableLast.lastIDs_empty]; rfl
  rw [cost, no] at path
  apply path.result
  intro z _ d
  have cnt := d.words.1
  rw [no, Int.natCast_zero] at cnt
  have eq : plan emptyBases 0 v 0 0 = plan emptyBases 0 0 0 0 := by simp [plan]
  have next := d.next
  have sorted := d.order.slots.sorted.saved.args.dest
  have desc := d.order.dest
  rw [eq] at next sorted desc
  refine ⟨cnt, next, sorted, desc, d.input.ports.countY, ?_⟩
  intro i hi
  refine Eq.trans ?_ (high s emptyBases u 0 v 0 0 hi)
  by_cases lt : i < 258
  · exact d.saved.parked i hi lt
  · apply d.saved.above (groups_le _ _)
    rw [eq]
    exact le_of_not_gt lt

theorem empty (s : Memory) :
    Runs (window emptyBases 0 0 0 0 0 0) buildText (install s emptyBases 0 0 0 0 0)
      69 (writes emptyBases 0 0 0 0 0)
      (fun z => z 22 = 0 ∧ z 249 = 258 ∧ z 201 = 258 ∧ z 204 = 258 ∧
        z 220 = 0 ∧ ∀ i, 256 < i → z i = s i) :=
  empty_rows s 0 0

#print axioms no_pairs
#print axioms zero_bits
#print axioms empty_rows
#print axioms empty

end Test
end CVPRelease.GroupBuild
