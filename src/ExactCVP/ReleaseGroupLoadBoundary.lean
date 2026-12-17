import ExactCVP.ReleaseGroupLoadResident
import ExactCVP.ReleaseGroupLoadInit

/-! # Empty schedules, zero dimensions, and unused raw capacity -/

namespace CVPRelease.GroupLoad

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt FitsTable)
open Split (IntTable)
open LabelMaterial (Pairs IdsAt idTable mids deltas)
open Spec (Coeff)
open Twice (Pair Cleared keepRows selectPairs)
open TileRows (chosen)
open DualDedup (Before sliceIDs sourceWidth pipelineWindow pipelineWrites pipelineTicks finish advance)
open DedupPayload (dataWidth)

variable {W : Window} {b : Bases} {r g m n u j k i a : ℕ} {s v z : Memory}
  {raw : List (Pair n)} {p : Pairs raw.length u} {A : IntTable u n}
  {C : Cleared m n} {h d : Coeff n} {P : Program} {t q : State}

variable {x : GroupBuild.Sources} {y w : ℕ} {Y : IntTable y n}

/-- The initializer returns a zero count and an intact bank, but no index
can invoke a group load on this stream. -/
theorem empty_init {ids : Pairs 0 u} (space : GroupBuild.Space x u 0 y m n)
    (e : GroupBuild.Entry x C A Y h ids s) (bd : GroupBuild.Bounds w C A Y h) :
    let b := ofPlan (GroupBuild.plan x 0 y m n)
    Runs (GroupBuild.window x u 0 y m n w) buildInit s (GroupBuild.ticks 0 y m n+9)
      (initWrites x 0 y m n 0)
      (fun z => Bank b 0 m 0 z ∧ z 22 = 0 ∧
        ∀ i, ¬i < (chosen (GroupSlice.records A ids)).length) := by
  have no : GroupBuild.groups A ids = 0 := by
    rw [GroupBuild.groups_eq, StableLast.lastIDs_empty]
    rfl
  have path := build_then_save space e bd
  dsimp only at path
  rw [no] at path
  apply path.result
  rintro z _ ⟨entry, count, _⟩
  exact ⟨by simpa only [GroupSlice.records_length] using entry.bank, count,
    fun _ lt => Nat.not_lt_zero _ (lt.trans_eq no)⟩

theorem zero_rows {X Y : IntTable r 0} {ids : Pairs r u} {F : ℕ}
    (out : DualDedup.Result F X Y (idTable ids) z) (pos : 0 < r) :
    let q := ids ⟨r-1, by omega⟩
    z 235 = 1 ∧ z 22 = 1 ∧ z 234 = ((F+10*r : ℕ) : ℤ) ∧
    z (z 237).toNat = (q.1.val : ℤ) ∧ z ((z 237).toNat+1) = (q.2.val : ℤ) ∧
    z (z 221).toNat = (q.1.val : ℤ) ∧ z ((z 221).toNat+1) = (q.2.val : ℤ) := by
  cases r with
  | zero => omega
  | succ r =>
    have mid := out.w.count
    have delta := out.z.count
    rw [DualDedup.zero_kept] at mid delta
    rw [out.w.ids, out.z.ids, Int.toNat_natCast, Int.toNat_natCast, out.next,
      DualDedup.finish_eq, Nat.mul_zero, Nat.mul_zero]
    exact ⟨mid, delta, rfl, out.mid.zero.2.1, out.mid.zero.2.2, out.delta.zero.2⟩

/-- Unfilled capacity is preserved even when the selected group is much
smaller than the total. This holds at each prefix via Returned.saved. -/
theorem Preserved.gaps {l : ℕ} {X Y : IntTable l m}
    (fr : Preserved b r X Y s z) (space : Space b r g m) (len : l ≤ r) :
    (∀ i, l*m ≤ i → i < r*m → z (b.F+i) = s (b.F+i) ∧ z (b.F+r*m+i) = s (b.F+r*m+i)) ∧
    ∀ i, l*2 ≤ i → i < r*2 → z (b.F+r*m+r*m+i) = s (b.F+r*m+r*m+i) := by
  have := space.high
  have := Nat.mul_le_mul_right m len
  have keep (i : ℕ) (lo : b.F ≤ i) (hi : i < b.work r m)
      (miss : i ∉ GroupSlice.outputs (b.slice r m) l m) : z i = s i :=
    fr.unused i (by omega) miss (fun e => hi.not_ge (DualDedup.touched_bounds e).1)
      (fun e => hi.not_ge ((DualDedup.le_advance ..).trans (DualDedup.touched_bounds e).1))
  constructor
  · intro i lo hi
    constructor <;> apply keep <;>
      (try simp only [GroupSlice.outputs, Bases.slice, Bases.work, Finset.mem_union, mem_rg]) <;> omega
  · intro i lo hi
    apply keep <;>
      (try simp only [GroupSlice.outputs, Bases.slice, Bases.work, Finset.mem_union, mem_rg]) <;> omega

namespace Test

/-- Both image arrays are empty and all row bases can coincide. Two
distinct ID pairs represent the same pair of empty coefficient vectors. -/
def small : Bases := ⟨259,257,261,257,257,265⟩
def blank : Cleared 0 0 := ⟨0,0,0⟩
def ids : Pairs 2 2 := ![(0,1),(1,0)]
def coeff : IntTable 2 0 := 0

noncomputable def put (s : Memory) : Memory :=
  let a := (((s.update 257 0).update 258 2).update 259 0).update 260 1
  let b := (((a.update 261 0).update 262 1).update 263 1).update 264 0
  let c := (((b.update 165 0).update 166 2).update 167 259).update 168 257
  let d := (((c.update 169 261).update 170 257).update 171 257).update 172 0
  d.update 173 265

theorem oneGroup : GroupBuild.groups coeff ids = 1 := by
  rw [GroupBuild.groups_eq]
  decide

theorem installed (s : Memory) : Arrays small blank coeff 0 ids (put s) ∧
    Bank small 2 0 0 (put s) := by
  have sorted : Radix.passes (GroupSlice.packed coeff ids) (List.finRange 2) 0 = [0,1] := by decide
  have desc : GroupOrder.descriptors (GroupSlice.packed coeff ids) = [(0,2)] := by decide
  refine ⟨⟨?_, fun _ i => Fin.elim0 i, fun _ i => Fin.elim0 i, ?_, ?_, ?_⟩, ?_⟩
  · rw [oneGroup]
    constructor <;> constructor <;> decide
  · intro i
    fin_cases i <;> simp [put, small, ids, Finsupp.update_apply]
  · rw [sorted]
    change WordsAt (put s) 259 [0,1]
    simp [wordsAt_cons, wordsAt_nil, put, Finsupp.update_apply]
  · rw [desc]
    change WordsAt (put s) 257 [0,2]
    simp [wordsAt_cons, wordsAt_nil, put, Finsupp.update_apply]
  · constructor <;> simp [put, small, Finsupp.update_apply]

theorem zero_dim (s : Memory) :
    let raw := GroupSlice.records coeff ids
    let d := (chosen raw)[0]'(show 0 < GroupBuild.groups coeff ids by rw [oneGroup]; decide)
    let p := reindex coeff ids
    ∃ z k, Visit (window small raw d blank coeff 0 p) small 0 raw d blank coeff 0 p (put s) z k ∧
      z 235 = 1 ∧ z 22 = 1 ∧ z 234 = 289 ∧ z 237 = 275 ∧ z 221 = 285 ∧
      z 275 = 1 ∧ z 276 = 0 ∧ z 285 = 1 ∧ z 286 = 0 ∧ z 289 = s 289 := by
  obtain ⟨a, bank⟩ := installed s
  have lt : 0 < GroupBuild.groups coeff ids := by rw [oneGroup]; decide
  obtain ⟨z, k, o⟩ := exact_run (a.entry bank) lt
  have equal : List.ofFn (sliceIDs (GroupSlice.records coeff ids)
      ((chosen (GroupSlice.records coeff ids))[0]'(show 0 < GroupBuild.groups coeff ids by
        rw [oneGroup]; decide)) (reindex coeff ids)) = List.ofFn ids := by
    decide
  have physical : DualDedup.Result 269 (mids blank coeff 0 ids) (deltas blank coeff ids)
      (idTable ids) z :=
    DualDedup.transfer_ids (fun _ q => DualDedup.Result 269 (mids blank coeff 0 q)
      (deltas blank coeff q) (idTable q) z) equal o.group.physical
  obtain ⟨nw, nz, ptr, w1, w2, z1, z2⟩ := zero_rows physical (by decide)
  rw [physical.w.ids, Int.toNat_natCast] at w1 w2
  rw [physical.z.ids, Int.toNat_natCast] at z1 z2
  have next : z 234 = 289 := ptr
  exact ⟨z, k, o, nw, nz, next, physical.w.ids, physical.z.ids, w1, w2, z1, z2,
    (o.frontier.2 289 (by rw [next]; decide)).trans (by simp [put, Finsupp.update_apply])⟩

end Test

#print axioms empty_init
#print axioms zero_rows
#print axioms Preserved.gaps
#print axioms Test.installed
#print axioms Test.zero_dim

end CVPRelease.GroupLoad
