import ExactCVP.ReleaseDirectPickSetup

/-! # Stable selection, exact frames and library contract -/

namespace CVPRelease.DirectPick

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_length fragment_seq)
open RSA.Machine.Primitives (coinFree)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Edge (Fits TableAt RowAt ExactRun)
open ScoreRAM (clearedX clearedV)

open CVPBase.Distance (key)

variable {m n u w : ℕ} {d : Site} {W : Window} {s v z : Memory}
  {A : Basis m n} {t : Fin m → ℚ} {xs : List (Coeff n)}

/-- The frame includes the three input regions, the entire shared zero row
and the unused part of the clean tail. -/
structure Protected (d : Site) (u n : ℕ) (s z : Memory) : Prop where
  frame : SameOutside (writes d u n) s z
  bank : ∀ i, 140 ≤ i → i ≤ 199 → z i = s i
  gap : z 257 = s 257
  before : ∀ i, 258 ≤ i → i < d.free+n → z i = s i
  tail : Guest.Clean (finish d u n) z
  source : z 218 = s 218
  free : z 248 = s 248

theorem protect (h : Input d A t xs s)
    (fr : SameOutside (writes d xs.length n) s z) :
    Protected d xs.length n s z := by
  have hi := h.bounds.high
  have low (i : ℕ) (lo : 140 ≤ i) (up : i ≤ 199) : z i = s i := by
    apply fr
    rw [mem_writes]
    exact not_or.mpr ⟨fun bad => by have := low_range bad; omega,by omega⟩
  have keep (i : ℕ) (lo : 257 ≤ i) (away : i < d.free+n ∨ finish d xs.length n ≤ i) :
      z i = s i := by
    apply fr
    rw [mem_writes]
    exact not_or.mpr ⟨fun bad => by have := low_range bad; omega,by omega⟩
  refine ⟨fr,low,keep _ le_rfl (.inl (by omega)),fun i l a => keep i (by omega) (.inl a),
    ?_,fr _ ?_,fr _ ?_⟩
  · intro i le
    exact (keep i (by unfold finish at le; omega) (.inr le)).trans
      (h.tail i (by unfold finish at le; omega))
  · rw [mem_writes]
    exact not_or.mpr ⟨by simp [regs,SparsePairs.mem_low],by omega⟩
  · rw [mem_writes]
    exact not_or.mpr ⟨by simp [regs,SparsePairs.mem_low],by omega⟩

theorem Protected.instance (p : Protected d u n s z) (a : Instance d m n s) :
    Instance d m n z :=
  ⟨(p.bank _ (by decide) (by decide)).trans a.dim,
   (p.bank _ (by decide) (by decide)).trans a.stride,
   (p.bank _ (by decide) (by decide)).trans a.matrix,
   (p.bank _ (by decide) (by decide)).trans a.target⟩

theorem zero_fit : Fits w (0 : Coeff n) := fun _ => Nat.zero_le _

theorem singleton_fit : ∀ y ∈ ([0] : List (Coeff n)), Fits w y := by
  intro y hy
  rw [List.mem_singleton] at hy
  subst y
  exact zero_fit

/-- The score and index are meaningful for every nonempty input, including
repeated rows. The empty case returns a physical zero row and a zero count. -/
structure Result (d : Site) (A : Basis m n) (t : Fin m → ℚ) (xs : List (Coeff n))
    (z : Memory) : Prop extends Pointers d xs.length n z where
  count : z 215 = (xs.length:ℤ)
  answer : RowAt z (z 217).toNat (CleanList.choose A t xs)
  clean : Guest.Clean (z 225).toNat z
  first : 0 < xs.length → SparsePairs.First (bases d xs.length n) A t xs z
  empty : xs.length = 0 → RowAt z (z 217).toNat (0 : Coeff n) ∧ z 33 = 0 ∧ z 220 = 0
  copy : TableAt z (bases d xs.length n).sums xs.get
  keys : WordsAt z (bases d xs.length n).scores (xs.map (key A t))
  rows : TableAt z d.rows xs.get
  matrix : TableAt z d.matrix (clearedX A t)
  target : RowAt z d.target (clearedV A t)

theorem Result.endpoints (r : Result d A t xs z) :
    (z 217).toNat = d.free+n+xs.length*n+xs.length ∧
    z 225 = z 217 + n ∧ (z 225).toNat = finish d xs.length n := by
  rw [r.winner,r.next,Int.toNat_natCast,Int.toNat_natCast]
  exact ⟨rfl,Nat.cast_add ..,rfl⟩

theorem complete (h : Input d A t xs s) (ptr : Pointers d xs.length n v)
    (fr : SameOutside (writes d xs.length n) s z)
    (scan : SameOutside (SparsePairs.searchWrites (bases d xs.length n) xs.length n) v z)
    (r : SparsePairs.Result (bases d xs.length n) A t xs [0] 0 z) :
    Result d A t xs z := by
  have high := h.bounds.high
  have p : Pointers d xs.length n z := by
    refine ⟨(scan _ ?_).trans ptr.winner,(scan _ ?_).trans ptr.next⟩ <;>
      rw [SparsePairs.mem_searchWrites,mem_output] <;> omega
  have saved := r.integer.input
  refine ⟨p,?_,?_,?_,?_,?_,?_,?_,saved.left,saved.matrix,saved.target⟩
  · simpa only [List.length_singleton,Nat.mul_one] using r.integer.count
  · rw [p.winner,Int.toNat_natCast]
    simpa only [zero_product] using r.answer
  · rw [p.next,Int.toNat_natCast]
    exact (protect h fr).tail
  · simpa only [List.length_singleton,Nat.mul_one,zero_product] using r.first
  · rw [p.winner,Int.toNat_natCast]
    simpa only [List.length_singleton,Nat.mul_one] using r.empty
  · have table := r.sums
    rw [zero_product] at table
    exact table
  · simpa only [zero_product] using r.keys

theorem pair_path (b : Bounds d m n xs.length)
    (ready : SparsePairs.Resident (bases d xs.length n) A t xs [0] 0 v)
    (fit : ∀ x ∈ xs, Fits w x) :
    ∃ z, ExactRun (arena d A t w xs.length) SparsePairs.searchText v z
      (SparsePairs.searchTicks xs.length m n)
      (SparsePairs.searchWrites (bases d xs.length n) xs.length n) ∧
      SparsePairs.Result (bases d xs.length n) A t xs [0] 0 z := by
  have lay : SparsePairs.Layout (arena d A t w xs.length) (bases d xs.length n) m n xs.length 1 :=
    b.layout le_rfl
  obtain ⟨z,searchPath,res⟩ := SparsePairs.list_exact (xs:=xs) (ys:=[0]) (h:=0) (w:=w)
    (A:=A) (t:=t) (H:=finish d xs.length n) (D:=bases d xs.length n) lay ready fit
    singleton_fit zero_fit
  refine ⟨z,?_,res⟩
  simpa only [arena,List.length_singleton,Nat.mul_one] using searchPath

theorem exact_run (h : Input d A t xs s) (fit : ∀ x ∈ xs, Fits w x) :
    ∃ z, ExactRun (arena d A t w xs.length) text s z (ticks xs.length m n)
      (writes d xs.length n) ∧ Result d A t xs z := by
  have room : finish d xs.length n ≤ (arena d A t w xs.length).hi := le_rfl
  obtain ⟨v,setupPath,ready,ptr⟩ := prepare h room
  obtain ⟨z,searchPath,res⟩ := pair_path h.bounds ready fit
  have path := (setupPath.enlarge (F:=writes d xs.length n) Finset.subset_union_left).seq
      (searchPath.enlarge Finset.subset_union_right)
  exact ⟨z,path,complete h ptr path.frame searchPath.frame res⟩

theorem contract (h : Input d A t xs s) (fit : ∀ x ∈ xs, Fits w x) :
    Runs (arena d A t w xs.length) text s (ticks xs.length m n) (writes d xs.length n)
      (fun z => Result d A t xs z ∧ Protected d xs.length n s z) ∧
    PrefixIn text s (ticks xs.length m n) (writes d xs.length n) := by
  obtain ⟨_,p,r⟩ := exact_run h fit
  exact ⟨p.runs ⟨r,protect h p.frame⟩,p.writes⟩

#print axioms protect
#print axioms Result.endpoints
#print axioms complete
#print axioms exact_run
#print axioms contract

end CVPRelease.DirectPick
