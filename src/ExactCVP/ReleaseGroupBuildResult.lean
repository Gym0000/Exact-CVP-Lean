import ExactCVP.ReleaseGroupBuildTransfer

/-! # Chronological chosen keys and physical slices -/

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

open StableLast (lastIDs)
open GroupSlice (decode)
open TileRows (key)

variable {x : Sources} {u r v m n w : ℕ} {s z : Memory}
  {C : Twice.Cleared m n} {A : IntTable u n} {Y : IntTable v n}
  {h : Fin n → ℤ} {p : Pairs r u}

variable {l : Plan}

/-- The chronological representatives of the very keys computed by the
RAM give exactly the chosen list, including its order. -/
theorem chosen_eq (A : IntTable u n) (p : Pairs r u) :
    (lastIDs (packed A p)).map (fun i => key (decode A (p i))) = chosen (records A p) := by
  have len := GroupSlice.records_length A p
  generalize eq : records A p = raw at len ⊢
  subst r
  have rep := GroupSlice.represents_iff.mpr eq
  have keys := KeyOrder.keys (GroupSlice.packed_same rep)
  unfold GroupSlice.Represents at rep
  simp only [rep] at keys
  exact keys

def groups (A : IntTable u n) (p : Pairs r u) := (chosen (records A p)).length

theorem groups_eq (A : IntTable u n) (p : Pairs r u) :
    groups A p = (lastIDs (packed A p)).length := by
  rw [groups, ← chosen_eq, List.length_map]

theorem groups_le (A : IntTable u n) (p : Pairs r u) : groups A p ≤ r := by
  rw [groups_eq]
  exact StableLast.lastIDs_length _

/-- The three original producer postconditions at one common return state.
The allocation pointer refers to capacity, even when every key coincides. -/
structure Built (l : Plan) (C : Twice.Cleared m n) (A : IntTable u n) (Y : IntTable v n)
    (h : Fin n → ℤ) (p : Pairs r u) (s : Memory) : Prop extends Rows l C A Y h p s where
  order : GroupOrder.Result l.left.label l.sorted l.tab l.stop l.desc n (packed A p) s
  next : s 249 = (l.next : ℤ)

/-- Reindex the same natural key function by the length of the decoded list. -/
def recordKey (A : IntTable u n) (p : Pairs r u) : Fin (records A p).length → ℕ :=
  packed A p ∘ Fin.cast (GroupSlice.records_length A p)

theorem Built.handoff_for (d : Built l C A Y h p s) {raw : List (Twice.Pair n)}
    (eq : records A p = raw) (len : raw.length = r) :
    GroupOrder.Handoff l.sorted l.tab l.desc raw (packed A p ∘ Fin.cast len) s := by
  subst r
  exact GroupSlice.common_handoff d.material d.order (GroupSlice.represents_iff.mpr eq)

/-- Handoff without a key-equivalence premise or an external raw list. -/
theorem Built.handoff (d : Built l C A Y h p s) :
    GroupOrder.Handoff l.sorted l.tab l.desc (records A p) (recordKey A p) s :=
  d.handoff_for rfl (GroupSlice.records_length A p)

theorem Built.words (d : Built l C A Y h p s) :
    s 22 = (groups A p : ℤ) ∧
    WordsAt s l.sorted (Radix.encode (Radix.passes (packed A p) (List.finRange r) n)) ∧
    WordsAt s l.desc (GroupOrder.encodePairs (GroupOrder.descriptors (packed A p))) :=
  ⟨d.handoff.count, d.order.words.2⟩

/-- All source words required by the slice code, with no output assumptions.
The physical descriptors contain offsets relative to register 201. -/
theorem Built.tables (d : Built l C A Y h p s) (o : GroupSlice.Destinations) :
    let B := GroupSlice.connect l.left l.sorted l.desc o
    s 201 = (B.sorted : ℤ) ∧ s 204 = (B.desc : ℤ) ∧ s 210 = (m : ℤ) ∧
    s 221 = (r : ℤ) ∧ s 224 = (B.pairs : ℤ) ∧ s 229 = (B.mid : ℤ) ∧ s 230 = (B.delta : ℤ) ∧
    GroupSlice.Tables B (LabelMaterial.mids C A h p) (LabelMaterial.deltas C A p)
      (LabelMaterial.idTable p) s :=
  ⟨d.order.slots.sorted.saved.args.dest, d.order.dest, d.material.original.num,
    d.material.material.input.args.count, d.material.material.input.args.pairs,
    d.material.original.mid, d.material.original.delta,
    GroupSlice.material_tables d.material l.sorted l.desc o⟩

/-- Both descriptor words and the stable ID stream are read from this
memory. Equal coefficient records at distinct positions remain distinct. -/
theorem Built.slice (d : Built l C A Y h p s) (o : GroupSlice.Destinations)
    (j : ℕ) (hj : j < (chosen (records A p)).length) :
    let B := GroupSlice.connect l.left l.sorted l.desc o
    let raw := records A p
    GroupSlice.Slice B (chosen raw).length j (GroupSlice.offset B j s)
      (GroupSlice.positions raw (chosen raw)[j]) s :=
  GroupSlice.handoff_slice d.handoff hj

/-- Complete caller contract including both semantic values and the frame. -/
structure Result (x : Sources) (C : Twice.Cleared m n) (A : IntTable u n) (Y : IntTable v n)
    (h : Fin n → ℤ) (p : Pairs r u) (s z : Memory) : Prop
    extends Built (plan x r v m n) C A Y h p z where
  input : Entry x C A Y h p z
  saved : Preserved x r v m n (groups A p) s z

theorem Result.free (d : Result x C A Y h p s z) :
    z 249 = ((x.d + space r v m n : ℕ) : ℤ) ∧ z 248 = (x.d : ℤ) ∧
    ∀ i, x.d + space r v m n ≤ i → z i = s i := by
  rw [← plan_end]
  exact ⟨d.next, d.input.ports.free, d.saved.above (groups_le A p)⟩

#print axioms chosen_eq
#print axioms groups_le
#print axioms Built.handoff
#print axioms Built.words
#print axioms Built.tables
#print axioms Built.slice
#print axioms Result.free

end CVPRelease.GroupBuild
