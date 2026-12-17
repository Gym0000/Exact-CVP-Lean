import ExactCVP.ReleaseSlotsLoop

/-! Public dictionary laws, stable views into the ID buffer, and a single
indirect read for callers traversing the identifiers in their original order. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.Slots

variable {w : Window} {u src dst out k b : ℕ} {f h : Fin u → ℕ}
variable {m : Memory} {ys xs : List (Fin u)} {i : Fin u}

/-- A dictionary on the original identifiers. Intervals are half open.
At every offset the key of the resident ID characterizes the whole group. -/
structure Partition (f : Fin u → ℕ) (ys : List (Fin u)) (h : Fin u → ℕ) : Prop where
  ordered : Ordered f ys
  rank : ∀ i, h i = ((List.finRange u).filter fun j => decide (f j < f i)).length
  equal : ∀ i j, h i = h j ↔ f i = f j
  increasing : ∀ i j, h i < h j ↔ f i < f j
  bound : ∀ i, h i + multiplicity f (f i) ≤ u
  separated : ∀ i j, f i < f j → h i + multiplicity f (f i) ≤ h j
  disjoint : ∀ i j, f i ≠ f j →
    Disjoint (rg (h i) (multiplicity f (f i))) (rg (h j) (multiplicity f (f j)))
  first : ∀ i, ∃ hk : h i < ys.length, f ys[h i] = f i ∧
    ∀ j (hj : j < ys.length), j < h i → f ys[j] < f i
  interval : ∀ i k (hk : k < ys.length), k ∈ rg (h i) (multiplicity f (f i)) ↔ f ys[k] = f i

theorem home_partition (ord : Ordered f ys) : Partition f ys (home f) :=
  ⟨ord, fun _ => rfl, home_eq_iff f, home_lt_iff f, home_bound f,
    fun _ _ => ordered_intervals, fun _ _ => intervals_disjoint, ord.first,
    fun i _ hk => ord.interval hk (f i)⟩

theorem Partition.canonical (part : Partition f ys h) : h = home f := funext part.rank

theorem Partition.rank_perm (part : Partition f ys h) (perm : xs.Perm (List.finRange u))
    (i : Fin u) : h i = (xs.filter fun j => decide (f j < f i)).length :=
  (part.rank i).trans (below_perm perm f (f i))

theorem Partition.lt (part : Partition f ys h) (i : Fin u) : h i < u :=
  part.canonical.symm ▸ home_lt f i

/-- Every record offset belongs to exactly one distinct dictionary value. -/
theorem Partition.cover (part : Partition f ys h) (k : ℕ) (hk : k < u) :
    ∃! a, ∃ i, a = h i ∧ k ∈ rg (h i) (multiplicity f (f i)) := by
  have lt := hk.trans_eq part.ordered.length.symm
  refine ⟨h ys[k], ⟨ys[k], rfl, (part.interval _ k lt).mpr rfl⟩, ?_⟩
  rintro _ ⟨i, rfl, hit⟩
  exact (part.equal _ _).mpr ((part.interval i k lt).mp hit).symm

theorem Result.partition (r : Result src dst out f ys m) : Partition f ys (home f) :=
  home_partition r.ordered

/-- A caller can use the stored value immediately as a bounded record index. -/
def index (f : Fin u → ℕ) (i : Fin u) : Fin u := ⟨home f i, home_lt f i⟩

theorem Result.read (r : Result src dst out f ys m) (i : Fin u) :
    m (out+i.val) = ((index f i).val : ℤ) := r.stored i

theorem Result.slice (r : Result src dst out f ys m) (c : ℕ) :
    WordsAt m (dst+below f c) (Radix.encode (ys.filter fun i => f i == c)) := by
  rw [← r.ordered.slice c]
  apply Radix.ids_iff.mp
  intro j hj
  simp only [List.length_take, List.length_drop] at hj
  have lt : below f c+j < ys.length := by omega
  rw [Nat.add_assoc, Radix.ids_iff.mpr r.saved.ids _ lt, List.getElem_take, List.getElem_drop]

theorem Result.stable_slice (r : Result src dst out f ys m)
    (stable : ∀ c, ys.filter (fun i => f i == c) = xs.filter (fun i => f i == c)) (i : Fin u) :
    multiplicity f (f i) = (xs.filter fun j => f j == f i).length ∧
    WordsAt m (dst+home f i) (Radix.encode (xs.filter fun j => f j == f i)) := by
  rw [← stable]
  exact ⟨multiplicity_perm r.ordered.perm _ _, r.slice _⟩

/-- Resident radix output is sufficient. No radix work registers or pair-width
bound are needed to invoke the scan on this stream. -/
theorem scan_radix_run (lay : Layout w src dst out f) (bound : ∀ i, f i < 2^b)
    (perm : xs.Perm (List.finRange u))
    (input : Groups.Input m src dst out f (Radix.passes f xs b)) :
    Runs w scan m (17*u+8) (writes out u)
      (Result src dst out f (Radix.passes f xs b)) :=
  scan_run lay ((Radix.passes_perm f xs b).trans perm) (Radix.passes_sorted bound xs) input

/-- Existential interface with physical residency and the complete partition
contract sharing one witness. The rank is also stated in the input order. -/
theorem scan_dictionary (lay : Layout w src dst out f) (bound : ∀ i, f i < 2^b)
    (perm : xs.Perm (List.finRange u)) (eq : ys = Radix.passes f xs b)
    (input : Groups.Input m src dst out f ys) :
    Runs w scan m (17*u+8) (writes out u) (fun v =>
      Groups.Input v src dst out f ys ∧ ∃ h : Fin u → ℕ, KeysAt v out h ∧ Partition f ys h ∧
        ∀ i, h i = (xs.filter fun j => decide (f j < f i)).length ∧
          WordsAt v (dst+h i) (Radix.encode (xs.filter fun j => f j == f i))) := by
  subst ys
  refine (scan_radix_run lay bound perm input).result ?_
  intro v _ r
  exact ⟨r.saved, home f, r.stored, r.partition, fun i =>
    ⟨r.partition.rank_perm perm i, (r.stable_slice (Radix.passes_stable f xs b) i).2⟩⟩

/-- One indexed read. The caller supplies the original ID in 20. The
dictionary base stays in 207 and the bounded first offset is returned in 24. -/
def lookup : Text := block [.add r[24] r[207] r[20], .load r[24] r[24]]

theorem lookup_clean : coinFree (lowered lookup) = true := rfl

theorem lookup_exact (high : 256 < out) (space : out+u ≤ w.hi)
    (ptr : m 207 = (out : ℤ)) (id : m 20 = (i.val : ℤ)) (table : KeysAt m out (home f)) :
    Exact w lookup m 2 {24} (fun v => v 24 = (home f i : ℤ) ∧ KeysAt v out (home f)) := by
  have wo : addressBits out ≤ (w.env 0).width := address_word (by omega)
  have wi : addressBits i.val ≤ (w.env 0).width := address_word (by omega)
  have off := home_lt f i
  have wh : addressBits (home f i) ≤ (w.env 0).width := address_word (i := home f i) (by omega)
  have wp : bits ((out : ℤ)+(i.val : ℤ)) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := out+i.val) (by omega)
  have addr : ((out : ℤ)+(i.val : ℤ)).toNat = out+i.val := by omega
  have ne (j : Fin u) : out+j.val ≠ 24 := by omega
  apply Exact.block
  · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses, operands,
      Finsupp.update_apply, ptr, id, wo, wi, wh, wp, addr, ne, table i]
    omega
  · simp [writesIn, Named.Op.lower, Op.writeAddress]
  · constructor
    · simp [evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, ptr, id, addr, ne, table i]
    · intro j
      simp [evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, ne, table j]

theorem lookup_run (high : 256 < out) (space : out+u ≤ w.hi)
    (ptr : m 207 = (out : ℤ)) (id : m 20 = (i.val : ℤ)) (table : KeysAt m out (home f)) :
    Runs w lookup m 2 {24} (fun v => v 24 = (home f i : ℤ) ∧ KeysAt v out (home f)) :=
  (lookup_exact high space ptr id table).runs

end CVPRelease.Slots
