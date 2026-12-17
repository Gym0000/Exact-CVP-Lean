import ExactCVP.ReleaseTurnTableCost

/-! # Readback of the wire image and its two ordered pair arrays -/

namespace CVPRelease.TurnTable

open LinftySVP.Algorithm (Memory)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {s u : Memory} {X c Y h N f k a n : ℕ}

variable {xs ys : List Grid.Width} {rs : List Request} {α : Type*}

/-- Read one triple at its absolute address. -/
def readAt (s : ℕ → ℤ) (a : ℕ) : Request :=
  ⟨(s a).toNat, (s (a+1)).toNat, (s (a+2)).toNat⟩

/-- The reader obtains both the base and the number of triples from RAM. -/
def read (s : ℕ → ℤ) : List Request :=
  (List.range (s 151).toNat).map fun k => readAt s ((s 150).toNat+3*k)

theorem read_at (table : WordsAt s f (encode rs)) (hk : k < rs.length) :
    readAt s (f+3*k) = rs[k] := by
  induction rs generalizing k f with
  | nil => simp at hk
  | cons r rs ih =>
    change WordsAt s f ((r.kind:ℤ) :: (r.x:ℤ) :: (r.y:ℤ) :: encode rs) at table
    rw [wordsAt_cons, wordsAt_cons, wordsAt_cons] at table
    obtain ⟨tag, left, right, rest⟩ := table
    cases k with
    | zero =>
      simp [readAt, tag, left, right]
    | succ k =>
      rw [show f+3*(k+1) = f+1+1+1+3*k by omega, List.getElem_cons_succ]
      exact ih rest (Nat.lt_of_succ_lt_succ hk)

theorem Result.read_eq (out : Result X c Y h N f u) :
    read u = requests X c Y h N := by
  rw [read, out.base, out.length, Int.toNat_natCast, Int.toNat_natCast]
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, requests_length]
  · intro i _ hi
    rw [List.getElem_map, List.getElem_range]
    exact read_at out.table hi

/-- Read both unsigned words. This keeps the original denominator. -/
def pair (s : ℕ → ℤ) (p : ℕ) : Grid.Width := ((s p).toNat, (s (p+1)).toNat)

theorem pair_list (data : WordsAt s a (GridRAM.pack xs)) :
    (List.range xs.length).map (fun i => pair s (a+2*i)) = xs := by
  apply List.ext_getElem
  · rw [List.length_map, List.length_range]
  · intro i _ hi
    have atPair := (GridRAM.pack_iff _).mp data i hi
    rw [List.getElem_map, List.getElem_range, pair, atPair.1, atPair.2,
      Int.toNat_natCast, Int.toNat_natCast]

/-- A pure interpretation. Even the zero request is interpreted exactly once. -/
def interpret (s : ℕ → ℤ) (D : Grid.Width → α) (H : Grid.Width → Grid.Width → α)
    (z : α) (r : Request) : α :=
  if r.kind = 1 then D (pair s r.x)
  else if r.kind = 2 then H (pair s r.x) (pair s r.y) else z

def decode (s : ℕ → ℤ) (D : Grid.Width → α) (H : Grid.Width → Grid.Width → α) (z : α) :=
  (read s).map (interpret s D H z)

theorem Result.decode_eq (out : Result X xs.length Y ys.length N f u)
    (left : WordsAt u X (GridRAM.pack xs)) (right : WordsAt u Y (GridRAM.pack ys))
    (D : Grid.Width → α) (H : Grid.Width → Grid.Width → α) (z : α) :
    decode u D H z = xs.map D ++ z :: xs.flatMap fun x =>
      ys.flatMap fun y => List.replicate N (H x y) := by
  rw [decode, out.read_eq, requests]
  have cold := pair_list left
  have hot := pair_list right
  conv_rhs =>
    rw [← cold, ← hot]
  simp only [List.map_append, List.map_cons, List.map_flatMap, List.map_replicate,
    List.map_map, List.flatMap_map, Function.comp_def]
  rfl

/-- The packed arrays may overlap one another. Each footprint must survive
when the claims about the returned descriptors refer to entry data. -/
structure Resident (s : Memory) (f T p : ℕ) (xs : List Grid.Width) : Prop where
  data : WordsAt s p (GridRAM.pack xs)
  apart : Disjoint (writes f T) (rg p (2*xs.length))

theorem Resident.before (data : WordsAt s a (GridRAM.pack xs)) (lo : 257 ≤ a)
    (hi : a+2*xs.length ≤ f) : Resident s f n a xs := by
  refine ⟨data, Finset.disjoint_left.mpr ?_⟩
  intro i hi' hmem
  rw [mem_writes] at hi'
  rw [mem_rg] at hmem
  omega

theorem Resident.keep (stored : Resident s f n a xs) (fr : SameOutside (writes f n) s u) :
    WordsAt u a (GridRAM.pack xs) := by
  apply wordsAt_frame stored.data fr
  rw [GridRAM.pack_length]
  exact stored.apart

/-- Read an actual cold or hot grid as originally packed, including any
coincident or nonreduced entries. -/
theorem Result.from_entry (out : Result X xs.length Y ys.length N f u)
    (fr : SameOutside (writes f (count xs.length ys.length N)) s u)
    (left : Resident s f (count xs.length ys.length N) X xs)
    (right : Resident s f (count xs.length ys.length N) Y ys)
    (D : Grid.Width → α) (H : Grid.Width → Grid.Width → α) (z : α) :
    decode u D H z = xs.map D ++ z :: xs.flatMap fun x =>
      ys.flatMap fun y => List.replicate N (H x y) :=
  out.decode_eq (left.keep fr) (right.keep fr) D H z

#print axioms read
#print axioms decode
#print axioms Result.read_eq
#print axioms Result.decode_eq
#print axioms Result.from_entry

end CVPRelease.TurnTable
