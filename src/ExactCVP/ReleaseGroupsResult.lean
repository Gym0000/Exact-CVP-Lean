import ExactCVP.ReleaseGroupsLoop

/-! Extensional and physical views of the result. Uniqueness makes it
possible to identify the exact table without running a separate list algorithm. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.Groups

variable {w : Window} {u src dst out k n a c j : ℕ} {f : Fin u → ℕ}
variable {m v : Memory} {ys xs : List (Fin u)} {ds : List Desc} {d : Desc}

theorem Partition.first (h : Partition f ys ys.length ds) (hd : d ∈ ds) :
    ∃ lt : d.start < ys.length, f ys[d.start] = d.key := by
  obtain ⟨pos, bound⟩ := h.valid d hd
  have lt : d.start < ys.length := by omega
  exact ⟨lt, h.uniform d hd _ lt ⟨le_rfl, by omega⟩⟩

theorem Partition.length_eq (h : Partition f ys ys.length ds) (hd : d ∈ ds) :
    d.len = (ys.filter (fun i => f i == d.key)).length := by
  rw [← h.rows_filter hd, h.rows_length hd]

theorem Partition.has_key (h : Partition f ys ys.length ds) (c : ℕ) :
    (∃ d ∈ ds, d.key = c) ↔ (ys.filter (fun i => f i == c)) ≠ [] := by
  constructor
  · rintro ⟨e, he, rfl⟩ eq
    have len := h.length_eq he
    rw [eq, List.length_nil] at len
    exact (h.valid _ he).1.ne' len
  · intro nonempty
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨mem, key⟩ := List.mem_filter.mp hi
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp mem
    obtain ⟨e, he, hit⟩ := h.cover j hj
    exact ⟨e, he, (h.uniform e he j hj hit).symm.trans (beq_iff_eq.mp key)⟩

theorem Partition.subset {es : List Desc} (h : Partition f ys ys.length ds)
    (other : Partition f ys ys.length es) : ds ⊆ es := by
  intro d hd
  obtain ⟨lt, key⟩ := h.first hd
  obtain ⟨e, he, hit⟩ := other.cover d.start lt
  have keys := key.symm.trans (other.uniform _ he _ lt hit)
  obtain ⟨lt', key'⟩ := other.first he
  have rev := (h.exact_key hd _ lt').mpr (key'.trans keys.symm)
  have start := le_antisymm rev.1 hit.1
  have len : d.len = e.len := by rw [h.length_eq hd, other.length_eq he, keys]
  have eq : d = e := by
    cases d
    cases e
    simp only [Desc.mk.injEq]
    exact ⟨keys, start, len⟩
  exact eq.symm ▸ he

/-- The coverage and order laws determine every descriptor and its slot. -/
theorem Partition.unique {es : List Desc} (h : Partition f ys ys.length ds)
    (other : Partition f ys ys.length es) : ds = es := by
  let _ : Std.Irrefl (fun x y : Desc => x.key < y.key) := ⟨fun x => lt_irrefl x.key⟩
  let _ : Std.Antisymm (fun x y : Desc => x.key < y.key) :=
    ⟨fun _ _ lt gt => False.elim (lt_asymm lt gt)⟩
  exact h.ordered.eq_of_mem_iff other.ordered (fun _ => ⟨fun mem => h.subset other mem, fun mem => other.subset h mem⟩)

/-- A key occurs in exactly one table entry precisely when it has an input row. -/
theorem Partition.stable_key (h : Partition f ys ys.length ds)
    (stable : ∀ c, ys.filter (fun i => f i == c) = xs.filter (fun i => f i == c)) (c : ℕ) :
    (∃! d, d ∈ ds ∧ d.key = c) ↔ (xs.filter (fun i => f i == c)) ≠ [] := by
  rw [← stable c, ← h.has_key]
  constructor
  · rintro ⟨d, ⟨hd, eq⟩, _⟩
    exact ⟨d, hd, eq⟩
  · rintro ⟨d, hd, eq⟩
    refine ⟨d, ⟨hd,eq⟩, ?_⟩
    rintro e ⟨he, eq'⟩
    exact h.key_injective he hd (eq'.trans eq.symm)

def Desc.words (d : Desc) : List ℤ := [d.key, d.start, d.len]

theorem words_length (ds : List Desc) : (ds.flatMap Desc.words).length = 3*ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp only [Desc.words, List.length_cons, List.length_nil]
    omega

theorem Table.words (h : Table m out ds) : WordsAt m out (ds.flatMap Desc.words) := by
  induction ds generalizing out with
  | nil => exact wordsAt_nil _ _
  | cons d ds ih =>
    have head : Triple m out d := h 0 (by simp)
    have tail : Table m (out+1+1+1) ds := by
      intro i hi
      rw [show out+1+1+1+3*i = out+3*(i+1) by omega]
      exact h (i+1) (by simpa using hi)
    simp only [List.flatMap_cons, Desc.words, List.cons_append, List.nil_append, wordsAt_cons]
    exact ⟨head.1, head.2.1, head.2.2, ih tail⟩

theorem Table.agree (h : Table m out ds) (other : Table v out ds) {i : ℕ}
    (lo : out ≤ i) (hi : i < out+3*ds.length) : m i = v i := by
  have lt : i-out < (ds.flatMap Desc.words).length := by rw [words_length]; omega
  have left := wordsAt_get h.words (i-out) lt
  have right := wordsAt_get other.words (i-out) lt
  simpa only [Nat.add_sub_of_le lo] using left.trans right.symm

theorem LastRecord.agree {p i : ℕ} (h : LastRecord p d m) (other : LastRecord p d v)
    (lo : 24 ≤ i) (hi : i < 31) : m i = v i := by
  interval_cases i <;>
    simp [h.ptr, h.fetched, h.key, h.stride, h.start, h.len, h.seen,
      other.ptr, other.fetched, other.key, other.stride, other.start, other.len, other.seen]

/-- Even scratch words are determined. The empty path leaves the unused
registers as they were in the caller. -/
theorem Result.memory_unique {s : Memory} {es : List Desc}
    (h : Result src dst out f ys ds m) (other : Result src dst out f ys es v)
    (left : SameOutside (footprint out ds.length) s m)
    (right : SameOutside (footprint out es.length) s v) : m = v := by
  obtain rfl := h.partition.unique other.partition
  apply Finsupp.ext
  intro i
  by_cases hit : i ∈ footprint out ds.length
  · by_cases fixed : i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 256
    · rcases fixed with rfl | rfl | rfl | rfl | rfl
      · exact h.pos.idx.trans other.pos.idx.symm
      · exact h.pos.rem.trans other.pos.rem.symm
      · exact h.count.trans other.count.symm
      · exact h.pos.unit.trans other.pos.unit.symm
      · exact h.ctrl.trans other.ctrl.symm
    by_cases empty : ds = []
    · subst ds
      simp only [footprint, List.length_nil, ite_true, startup, Finset.mem_insert,
        Finset.mem_singleton, show ctl = 256 from rfl] at hit
      have a : m 26 = 0 ∧ m 30 = 0 := h.scratch
      have b : v 26 = 0 ∧ v 30 = 0 := other.scratch
      rcases (show i = 26 ∨ i = 30 by omega) with rfl | rfl
      · exact a.1.trans b.1.symm
      · exact a.2.trans b.2.symm
    have inside := mem_writes.mp (footprint_sub hit)
    by_cases work : 24 ≤ i ∧ i < 31
    · have a : LastRecord (out+3*(ds.length-1)) (ds.getLast empty) m := by
        simpa [Scratch, List.getLast?_eq_some_getLast empty] using h.scratch
      have b : LastRecord (out+3*(ds.length-1)) (ds.getLast empty) v := by
        simpa [Scratch, List.getLast?_eq_some_getLast empty] using other.scratch
      exact a.agree b work.1 work.2
    exact h.table.agree other.table (by omega) (by omega)
  · exact (left _ hit).trans (right _ hit).symm

/-- At the returned start offset the original ID buffer itself is a buffer
for the stable group. No copy or renumbering is needed. -/
theorem Result.slice (r : Result src dst out f ys ds m) (hd : d ∈ ds) :
    WordsAt m (dst+d.start) (Radix.encode (d.rows ys)) := by
  apply Radix.ids_iff.mp
  intro i hi
  have lt : d.start+i < ys.length := by
    rw [r.partition.rows_length hd] at hi
    have := (r.partition.valid d hd).2
    omega
  rw [Nat.add_assoc, (Radix.ids_iff.mpr r.saved.ids) _ lt]
  simp only [Desc.rows, List.getElem_take, List.getElem_drop]

theorem Result.stable_slice (r : Result src dst out f ys ds m)
    (h : Grouped f xs ys ds) (hd : d ∈ ds) :
    d.len = (xs.filter (fun i => f i == d.key)).length ∧
    WordsAt m (dst+d.start) (Radix.encode (xs.filter (fun i => f i == d.key))) := by
  rw [← h.stable d hd]
  exact ⟨(r.partition.rows_length hd).symm, r.slice hd⟩

end CVPRelease.Groups
