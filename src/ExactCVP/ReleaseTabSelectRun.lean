import ExactCVP.ReleaseTabSelectDedup

/-! Full selector on raw signed coefficient rows. -/

namespace CVPRelease.TabSelect

open LinftySVP.Algorithm (Memory Program State run addressBits bits bits_mul_bound)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable TableAt RowAt)
open TableRows (distinct select score margin)

def footprint (B : Buffers) (u n k r : ℕ) :=
  dedupWrites B u n k ∪ residentWrites B k n r

def ticks (p n u b k : ℕ) :=
  dedupTicks u n b k + residentTicks p n u k

def dedupRate (n w : ℕ) := (12 + 16*n + 7*w) + DistinctRows.rate n w n

def rate (p n w bu : ℕ) := dedupRate n w + residentRate p n bu

theorem dedup_ticks_le {u n b k w : ℕ} (hk : k ≤ u) (hb : b ≤ w) :
    dedupTicks u n b k ≤ (u+1)*dedupRate n w := by
  rw [dedupTicks, dedupRate, Nat.mul_add, DedupPayload.widthTicks_eq]
  apply Nat.add_le_add
  · rw [Nat.add_mul, one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm u 16 n]
    omega
  · apply (DistinctRows.ticksFor_le hk).trans
    apply (DistinctRows.ticks_le u n b).trans
    apply Nat.mul_le_mul_left
    have := Nat.mul_le_mul_right n (Nat.add_le_add_right hb 1)
    unfold DistinctRows.rate
    omega

theorem ticks_le (p n : ℕ) {u b k w : ℕ} (hk : k ≤ u) (hb : b ≤ w) :
    ticks p n u b k ≤ (u+1)*rate p n w u.size := by
  rw [ticks, rate, Nat.mul_add]
  exact Nat.add_le_add (dedup_ticks_le hk hb) (resident_ticks_le p n hk)

variable {W : Window} {B : Buffers} {c : Scalars} {p n u w k : ℕ}
  {s v : Memory} {X : IntTable p n} {y : Fin p → ℤ} {xs : List (Coeff n)}
  {A : Basis p n} {t : Fin p → ℚ} {qSq : ℚ}

/-- Compositional proof with initial descriptor and three input arrays
only. The intermediate active count is supplied by the first return. -/
theorem selector_run (l : Allocation W B p n xs.length) (h : Input B c X y xs s)
    (fit : Bounds c X y xs w) (wide : width p n xs.length w ≤ W.width)
    (rep : Represents c X y A t qSq) :
    Runs W selector s (ticks p n xs.length (DedupPayload.dataWidth xs.get) (distinct xs).length)
      (footprint B xs.length n (distinct xs).length (answer c A t qSq xs).length)
      (Result B c X y A t qSq xs) := by
  apply (dedup_run l h fit wide).seq
  intro _ _ done
  exact resident_run l.toLayout done.resident fit wide rep

/-- A single witness with the exact count, output list and dense cells.
The prefix write set stops at the returned payload length. -/
theorem contract (l : Allocation W B p n xs.length) (h : Input B c X y xs s)
    (fit : Bounds c X y xs w) (wide : width p n xs.length w ≤ W.width)
    (rep : Represents c X y A t qSq) :
    let E := footprint B xs.length n (distinct xs).length (answer c A t qSq xs).length
    ∃ v j, Edge.ExactRun W selector s v j E ∧ j ≤ (xs.length+1)*rate p n w xs.length.size ∧
      PrefixIn selector s j E ∧ SameOutside E s v ∧
      Result B c X y A t qSq xs v ∧
      TrimRAM.readRows n v = select (score A t) (margin c.n₀ qSq) xs ∧
      v 41 = ((select (score A t) (margin c.n₀ qSq) xs).length : ℤ) ∧
      TableAt v B.out (select (score A t) (margin c.n₀ qSq) xs).get := by
  obtain ⟨v, j, path, cost, result, frame, prefixIn⟩ := selector_run l h fit wide rep
  have step := ticks_le p n (distinct_le xs) (DedupPayload.dataWidth_le_iff.mpr fit.rows)
  exact ⟨v, j, ⟨path, frame, prefixIn⟩, cost.trans step, prefixIn, frame, result, result.read,
    result.length, result.dense⟩

variable {H L : ℕ} {P : Program} {a : State}

/-- The paid placement works with arbitrary surrounding code and starting
clock. The window is measured entirely from the logical inputs. -/
theorem selector_placed
    (l : Allocation (window H p n xs.length (dataWidth c X y xs)) B p n xs.length)
    (h : Input B c X y xs a.mem) (rep : Represents c X y A t qSq)
    (live : a.halted = false) (atPC : At P a.pc (program a.pc)) (limit : a.pc+441 ≤ L) :
    let w := dataWidth c X y xs
    let k := (distinct xs).length
    let E := footprint B xs.length n k (answer c A t qSq xs).length
    ∃ z j, Charged H L p n xs.length w (rate p n w xs.length.size) selector P a z j
        (ticks p n xs.length (DedupPayload.dataWidth xs.get) k) E ∧
      z.pc = a.pc+441 ∧ Result B c X y A t qSq xs z.mem := by
  have fit := bounds_data c X y xs
  have step := ticks_le p n (distinct_le xs) (DedupPayload.dataWidth_le_iff.mpr fit.rows)
  obtain ⟨z, j, path, done⟩ := charge (selector_run l h fit le_rfl rep) step live atPC limit
  exact ⟨z, j, path, path.pc, done⟩

/-- Interpret exactly the signed words of the three raw input arrays. -/
def roots (B : Buffers) (u n : ℕ) (s : Memory) : List (Coeff n) :=
  List.ofFn (Edge.tableView s B.rows.source u n)

theorem input_view (h : Args B c p n u s) :
    Input B c (Edge.tableView s B.matrix p n) (Edge.rowView s B.target p)
      (roots B u n s) s := by
  refine ⟨by simpa only [roots, List.length_ofFn] using h, fun _ _ => rfl, fun _ => rfl, ?_⟩
  intro i j
  rw [List.get_eq_getElem]
  unfold roots at i ⊢
  rw [List.getElem_ofFn]
  rfl

theorem from_memory
    (args : Args B c p n u a.mem)
    (rep : Represents c (Edge.tableView a.mem B.matrix p n) (Edge.rowView a.mem B.target p)
      A t qSq)
    (l : Allocation (window H p n u (dataWidth c (Edge.tableView a.mem B.matrix p n)
      (Edge.rowView a.mem B.target p) (roots B u n a.mem))) B p n u)
    (live : a.halted = false) (atPC : At P a.pc (program a.pc)) (limit : a.pc+441 ≤ L) :
    let xs := roots B u n a.mem
    let w := dataWidth c (Edge.tableView a.mem B.matrix p n) (Edge.rowView a.mem B.target p) xs
    let k := (distinct xs).length
    let E := footprint B u n k (answer c A t qSq xs).length
    ∃ z j, Charged H L p n u w (rate p n w u.size) selector P a z j
        (ticks p n u (DedupPayload.dataWidth xs.get) k) E ∧
      z.pc = a.pc+441 ∧ Result B c (Edge.tableView a.mem B.matrix p n)
        (Edge.rowView a.mem B.target p) A t qSq xs z.mem := by
  have len : (roots B u n a.mem).length = u := List.length_ofFn
  have layout : Allocation (window H p n (roots B u n a.mem).length
      (dataWidth c (Edge.tableView a.mem B.matrix p n) (Edge.rowView a.mem B.target p)
        (roots B u n a.mem))) B p n (roots B u n a.mem).length := by rw [len]; exact l
  simpa only [len] using selector_placed layout (input_view args) rep live atPC limit

#print axioms ticks
#print axioms rate
#print axioms ticks_le
#print axioms selector_run
#print axioms contract
#print axioms selector_placed
#print axioms from_memory

end CVPRelease.TabSelect
