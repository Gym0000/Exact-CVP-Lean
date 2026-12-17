import ExactCVP.ReleaseCorrPassReplay

/-! # Exact high writes and exclusion of reads from caller memory -/

namespace CVPRelease.CorrPass

open LinftySVP.Algorithm (Program Memory State run bits)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Layered (AtSteps memoryAddresses)
open Spec (Basis Coeff)
open Correction (count)
open CorrInit (Config)
open RSA.RAM.Lib.Compose (wordsAt_get)

variable {m n a q i k : ℕ} {P : Program} {s y v z : State}
  {p : Config} {B : Basis m n} {t : Fin m → ℚ} {us R : List (Coeff n)}

/-- Exclusive end of all source arrays, without a cap-dependent padding term. -/
def frontier (p : Config) (m n K : ℕ) :=
  max (p.moveBase+K*n) (max (p.matrixBase+m*n) (p.targetBase+m))

/-- The caller may change an old word independently of the physical inputs. -/
def Free (p : Config) (m n K rows a i : ℕ) : Prop :=
  111 ≤ i ∧ (i < a ∨ a+rows*n ≤ i) ∧
  (i < p.matrixBase ∨ p.matrixBase+m*n ≤ i) ∧
  (i < p.targetBase ∨ p.targetBase+m ≤ i) ∧
  (i < p.moveBase ∨ p.moveBase+K*n ≤ i)

theorem Entry.edit {u : Memory} (h : Entry p B t us R a q u)
    (free : Free p m n us.length R.length a i) (x : ℤ) :
    Entry p B t us R a q (u.update i x) := by
  obtain ⟨lo, roots, mat, target, moves⟩ := free
  have same (l : ℕ) (ne : l ≠ i) : u.update i x l = u l := by
    simp [Finsupp.update_apply, ne]
  have ports := h.raw.ports
  refine ⟨⟨?_, h.raw.space, ?_, ?_, ?_⟩, ?_, h.buffers,
    h.roots.keep (fun l _ _ => same l (by omega))⟩
  · exact ⟨(same _ (by omega)).trans ports.rows, (same _ (by omega)).trans ports.cols,
      (same _ (by omega)).trans ports.base, (same _ (by omega)).trans ports.matrix,
      (same _ (by omega)).trans ports.target, (same _ (by omega)).trans ports.moves,
      (same _ (by omega)).trans ports.number, (same _ (by omega)).trans ports.budget⟩
  · intro j l
    have := Edge.flat_bound j l
    exact (same _ (by omega)).trans (h.raw.matrix j l)
  · exact fun j => (same _ (by omega)).trans (h.raw.target j)
  · exact CorrBatch.Rows.keep (xs := us) (p := p.moveBase) h.raw.moves
      (fun l _ _ => same l (by omega))
  · exact ⟨(same _ (by omega)).trans h.ports.roots, (same _ (by omega)).trans h.ports.length,
      (same _ (by omega)).trans h.ports.dest⟩

namespace Execution

variable (r : Execution p B t us R a q P s y v z k)
include r

theorem excluded (outside :
    i ∉ footprint p (count us) n q ((CleanList.survivors B t us R p.cap).length*n)) :
    ¬ Written P s (prepTicks n+k) i := by
  rintro ⟨j, lt, w, hw, live, op, get, hit⟩
  exact outside (r.writes j lt w hw live op get i hit)

/-- If a free word is never written, it cannot be accessed. Moreover it
must be possible to leave an arbitrarily large value there at return. -/
theorem unwritten (free : Free p m n us.length R.length a i)
    (miss : ¬ Written P s (prepTicks n+k) i) (b : ℕ) :
    AtSteps P (prepTicks n+k) s (fun u op => i ∉ memoryAddresses u op) ∧
    ∃ s' y' v' z' k', Execution p B t us R a q P s' y' v' z' k' ∧ b < bits (z'.mem i) := by
  let d := params p B t us R s.pc
  let W := max (prepTime p m n R.length s.pc) d.operandBound
  let x : ℤ := ↑(2^(max W b) : ℕ)
  let s' := { s with mem := s.mem.update i x }
  have large : max W b < bits (s'.mem i) := by
    change max W b < bits (s.mem.update i x i)
    rw [Finsupp.update_apply, ite_eq_left rfl]
    change max W b < (2^(max W b) : ℕ).size
    exact lt_of_not_ge (fun le => (Nat.lt_irrefl _) (Nat.size_le.mp le))
  obtain ⟨y', v', z', k', alt⟩ := run_pass (s := s') r.code r.liveIn (r.entry.edit free x)
  obtain ⟨safe, eq⟩ := r.compare alt rfl (fun l ne => by simp [s', Finsupp.update_apply, ne])
    ((le_max_left W b).trans_lt large)
    (fun j lt w hw on op get => (alt.access j lt w hw on op get).2) miss
  exact ⟨safe, s', y', v', z', k', alt, by rw [eq]; exact (le_max_right ..).trans_lt large⟩

/-- Only the accepted prefix is written in the gap. This is a biconditional
on physical write targets, even if a stored value happens to be unchanged. -/
theorem gap_writes (lo : 257 ≤ i) (hi : i < p.base) :
    Written P s (prepTicks n+k) i ↔
      q ≤ i ∧ i < q + (CleanList.survivors B t us R p.cap).length*n := by
  have bound := r.entry.raw.space.bounds
  have base : p.base ≤ p.desc (count us) := Nat.le_add_right ..
  constructor
  · intro hit
    by_contra outside
    exact r.excluded (by rw [mem_footprint]; omega) hit
  · rintro ⟨start, stop⟩
    let ys := CleanList.survivors B t us R p.cap
    have short : ys.length ≤ R.length := List.length_filterMap_le ..
    have out := Nat.mul_le_mul_right n short
    have endAt : i < q+ys.length*n := stop
    have sep := r.entry.buffers.apart
    have mat := r.entry.raw.space.matrix
    have target := r.entry.raw.space.target
    have free : Free p m n us.length R.length a i := by unfold Free; omega
    by_contra miss
    have len : i-q < (CorrInit.moveWords ys).length := by rw [CorrInit.moveWords_length]; omega
    obtain ⟨_, _, _, _, _, _, alt, large⟩ :=
      r.unwritten free miss (bits (CorrInit.moveWords ys)[i-q])
    have eq := wordsAt_get alt.dense.2.2.2 (i-q) len
    rw [Nat.add_sub_of_le start] at eq
    rw [eq] at large
    exact (lt_irrefl _) large

/-- The untouched bank and gap exclude both direct and indirect reads. -/
theorem isolated (lo : 113 ≤ i) (hi : i < p.base) (ctrl : i ≠ 256)
    (input : i < a ∨ a+R.length*n ≤ i)
    (output : i < q ∨ q+(CleanList.survivors B t us R p.cap).length*n ≤ i) :
    AtSteps P (prepTicks n+k) s (fun u op => i ∉ memoryAddresses u op) := by
  have bound := r.entry.raw.space.bounds
  have base : p.base ≤ p.desc (count us) := Nat.le_add_right ..
  have mat := r.entry.raw.space.matrix
  have target := r.entry.raw.space.target
  have free : Free p m n us.length R.length a i := by unfold Free; omega
  exact (r.unwritten free (r.excluded (by rw [mem_footprint]; omega)) 0).1

theorem beyond (hi : frontier p m n us.length ≤ i) :
    AtSteps P (prepTicks n+k) s (fun u op => i ∉ memoryAddresses u op) := by
  have bound := r.entry.raw.space.bounds
  have base : p.base ≤ p.desc (count us) := Nat.le_add_right ..
  have src := r.entry.buffers.inputEnd
  have dst := r.entry.buffers.outputEnd
  have short : (CleanList.survivors B t us R p.cap).length ≤ R.length :=
    List.length_filterMap_le ..
  have := Nat.mul_le_mul_right n short
  unfold frontier at hi
  have free : Free p m n us.length R.length a i := by unfold Free; omega
  exact (r.unwritten free (r.excluded (by rw [mem_footprint]; omega)) 0).1

/-- Prefix access bound using the caller's actual one-past frontier.
This remains true even if cap exceeds every memory address. -/
theorem frontier_bounds :
    let d := params p B t us R s.pc
    PrefixBounds P s (prepTicks n+k) (frontier p m n us.length)
      (max (prepTime p m n R.length s.pc) d.operandBound) := by
  apply Correction.prefix_of_access
  intro j lt w hw on op get
  exact ⟨fun l mem => lt_of_not_ge fun hi => r.beyond hi j lt w hw on op get mem,
    (r.access j lt w hw on op get).2⟩

end Execution

#print axioms Execution.gap_writes
#print axioms Execution.isolated
#print axioms Execution.frontier_bounds

end CVPRelease.CorrPass
