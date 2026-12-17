import ExactCVP.ReleaseNextTurnPaths

/-! # Provenance and actual chronological suffixes -/

namespace CVPRelease.NextTurn

open LinftySVP.Algorithm (Memory Program State bits addressBits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open scoped RSA.Machine.Primitives
open TurnTable (Request)
open Edge (Log)
open GridRAM (PairAt)
open FlagImage (Local)
open TurnTable (requests encode pair read readAt interpret count fallback trial)
open GridRAM (pack)

variable {m v : Memory} {X Y N f d F n L k : ℕ} {xs ys : List Grid.Width}
  {rs skip rest : List Request} {r : Request} {q : Grid.Width}

/-- Only addresses of actual rows need to be high. Empty sources do not
require even a nonzero base. -/
def Rows (m : Memory) (X : ℕ) (xs : List Grid.Width) : Prop :=
  ∀ i (hi : i < xs.length), Row m (X+2*i) xs[i]

theorem rows_of_pack (data : WordsAt m X (pack xs)) (high : xs ≠ [] → 257 ≤ X)
    (pos : ∀ q ∈ xs, Positive q) : Rows m X xs := by
  intro i hi
  have lo := high (by intro eq; simp [eq] at hi)
  exact ⟨by omega,(GridRAM.pack_iff xs).mp data i hi,pos _ (List.getElem_mem hi)⟩

theorem Rows.data (h : Rows m X xs) : WordsAt m X (pack xs) :=
  (GridRAM.pack_iff xs).mpr fun i hi => (h i hi).data

theorem Rows.keep (h : Rows m X xs) (fr : ∀ i, 257 ≤ i → v i = m i) : Rows v X xs :=
  fun i hi => (h i hi).keep fr

theorem Row.pair_eq (h : Row m X q) : pair m X = q := by
  simp [pair,h.data.1,h.data.2]

/-- Every occurrence has an address witness in the correct table.
A trial also witnesses a nonempty copy range. -/
inductive Origin (X c Y h N : ℕ) : Request → Prop where
  | direct (i : ℕ) (hi : i < c) : Origin X c Y h N (TurnTable.direct X i)
  | pick : Origin X c Y h N fallback
  | hot (i j : ℕ) (hi : i < c) (hj : j < h) (copies : 0 < N) :
      Origin X c Y h N (trial X Y i j)

theorem origin {c h : ℕ} (mem : r ∈ requests X c Y h N) : Origin X c Y h N r := by
  rw [requests,List.mem_append,List.mem_cons] at mem
  rcases mem with a | eq | a
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp a
    exact .direct i (List.mem_range.mp hi)
  · rw [eq]
    exact .pick
  · obtain ⟨i,hi,b⟩ := List.mem_flatMap.mp a
    obtain ⟨j,hj,b⟩ := List.mem_flatMap.mp b
    obtain ⟨pos,eq⟩ := List.mem_replicate.mp b
    rw [eq]
    exact .hot i j (List.mem_range.mp hi) (List.mem_range.mp hj) (by omega)

theorem Origin.valid {c h : ℕ} (o : Origin X c Y h N r) :
    (r.kind = 0 ∧ r.x = 0 ∧ r.y = 0) ∨
    (r.kind = 1 ∧ (∃ i < c, r.x = X+2*i) ∧ r.y = 0) ∨
    (r.kind = 2 ∧ (∃ i < c, r.x = X+2*i) ∧ (∃ j < h, r.y = Y+2*j) ∧ 0 < N) := by
  cases o with
  | pick => exact .inl ⟨rfl,rfl,rfl⟩
  | direct i hi => exact .inr (.inl ⟨rfl,⟨i,hi,rfl⟩,rfl⟩)
  | hot i j hi hj copies => exact .inr (.inr ⟨rfl,⟨i,hi,rfl⟩,⟨j,hj,rfl⟩,copies⟩)

/-- The invariant can be re-established after a caller changes its
frontier. Neither the order nor the number of copies is recomputed. -/
structure Table (m : Memory) (X : ℕ) (xs : List Grid.Width) (Y : ℕ) (ys : List Grid.Width)
    (N d : ℕ) (rs : List Request) : Prop where
  args : TurnTable.Inputs X xs.length Y ys.length N m
  cold : Rows m X xs
  hot : Rows m Y ys
  high : 257 ≤ d
  base : m 150 = (d:ℤ)
  length : m 151 = (rs.length:ℤ)
  data : WordsAt m d (encode rs)
  valid : ∀ r ∈ rs, Origin X xs.length Y ys.length N r

theorem of_result (out : TurnTable.Result X xs.length Y ys.length N f m) (hf : 258 ≤ f)
    (cold : Rows m X xs) (hot : Rows m Y ys) :
    Table m X xs Y ys N f (requests X xs.length Y ys.length N) :=
  ⟨out.args,cold,hot,by omega,out.base,by rw [TurnTable.requests_length]; exact out.length,
    out.table,fun _ mem => origin mem⟩

theorem of_resident (out : TurnTable.Result X xs.length Y ys.length N f v) (hf : 258 ≤ f)
    (fr : SameOutside (TurnTable.writes f (count xs.length ys.length N)) m v)
    (cold : TurnTable.Resident m f (count xs.length ys.length N) X xs)
    (hot : TurnTable.Resident m f (count xs.length ys.length N) Y ys)
    (hx : xs ≠ [] → 257 ≤ X) (hy : ys ≠ [] → 257 ≤ Y)
    (px : ∀ q ∈ xs, Positive q) (py : ∀ q ∈ ys, Positive q) :
    Table v X xs Y ys N f (requests X xs.length Y ys.length N) :=
  of_result out hf (rows_of_pack (cold.keep fr) hx px) (rows_of_pack (hot.keep fr) hy py)

theorem accepted_positive {a b : ℕ} (A : Spec.Basis a b) (depth : ℕ) :
    ∀ q ∈ TurnTable.accepted A depth, Positive q := by
  intro q hq
  have mem := (List.mem_filter.mp hq).1
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp mem
  obtain ⟨ha,hb,_⟩ := Grid.matrixGrid_valid A hw
  exact ⟨Nat.mul_pos ha ha,Nat.mul_pos hb hb⟩

theorem words_suffix {as bs : List ℤ} (data : WordsAt m d (as ++ bs)) :
    WordsAt m (d+as.length) bs := by
  intro i
  have hi : as.length+i.val < (as ++ bs).length := by simp
  simpa only [List.get_eq_getElem, List.getElem_append_right (Nat.le_add_right ..),
    Nat.add_sub_cancel_left, Nat.add_assoc] using data ⟨as.length+i.val,hi⟩

namespace Table

theorem read_eq (h : Table m X xs Y ys N d rs) : read m = rs := by
  rw [TurnTable.read,h.base,h.length,Int.toNat_natCast,Int.toNat_natCast]
  apply List.ext_getElem
  · rw [List.length_map,List.length_range]
  · intro i _ hi
    rw [List.getElem_map,List.getElem_range]
    exact TurnTable.read_at h.data hi

theorem head (h : Table m X xs Y ys N d (r::rs)) : Head d rs.length r m := by
  have data := h.data
  change WordsAt m d ((r.kind:ℤ)::(r.x:ℤ)::(r.y:ℤ)::encode rs) at data
  rw [wordsAt_cons,wordsAt_cons,wordsAt_cons] at data
  exact ⟨h.high,h.base,h.length,data.1,data.2.1,data.2.2.1⟩

/-- An arbitrary caller can provide the two updated header words and
retain the immutable ports and high cells. -/
theorem suffix (h : Table m X xs Y ys N d rs) (eq : rs = skip ++ rest)
    (ports : ∀ i, 115 ≤ i → i ≤ 132 → v i = m i)
    (high : ∀ i, 257 ≤ i → v i = m i)
    (ptr : v 150 = ((d+3*skip.length:ℕ):ℤ)) (left : v 151 = (rest.length:ℤ)) :
    Table v X xs Y ys N (d+3*skip.length) rest := by
  have args : TurnTable.Inputs X xs.length Y ys.length N v := by
    constructor <;> rw [ports _ (by decide) (by decide)] <;>
      first | exact h.args.coldBase | exact h.args.cold | exact h.args.hotBase |
        exact h.args.hot | exact h.args.copies
  have lo := h.high
  refine ⟨args,h.cold.keep high,h.hot.keep high,by omega,ptr,left,?_,?_⟩
  · have data := h.data
    rw [eq,TurnTable.encode_append] at data
    have tail := words_suffix data
    rw [TurnTable.encode_length] at tail
    intro i
    rw [high _ (by omega)]
    exact tail i
  · intro r hr
    apply h.valid
    rw [eq]
    exact List.mem_append_right _ hr

end Table

/-- A view of a suffix for specifications only. The physical transition
between consecutive headers is proved separately by the machine run. -/
noncomputable def atSuffix (m : Memory) (d : ℕ) (skip rest : List Request) : Memory :=
  (m.update 150 ((d+3*skip.length:ℕ):ℤ)).update 151 (rest.length:ℤ)

theorem Table.atSuffix (h : Table m X xs Y ys N d rs) (eq : rs = skip ++ rest) :
    Table (NextTurn.atSuffix m d skip rest) X xs Y ys N (d+3*skip.length) rest := by
  apply h.suffix eq <;> simp [NextTurn.atSuffix,Finsupp.update_apply] <;> intros <;> split_ifs <;> omega

#print axioms origin
#print axioms of_result
#print axioms of_resident
#print axioms accepted_positive
#print axioms Table.suffix
#print axioms Table.atSuffix

end CVPRelease.NextTurn
