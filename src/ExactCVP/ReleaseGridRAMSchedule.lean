import ExactCVP.ReleaseGridRAMReadLog

/-! # All physical loads and stores in a single schedule -/

namespace CVPRelease.GridRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open Edge (ExactRun Observed Log)
open Chunks (indirect blockLog)

variable {W : Window} {s u : Memory} {m n g d j i a : ℕ} {q : Grid.Width}

open Chunks (Access)

variable {p : ℕ} {A : Basis m n} {xs : List ℤ}

/-- Exactly one store per word, in increasing order. -/
def stores : ℕ → List ℤ → List Access
  | _, [] => []
  | a, z :: zs => .write a z :: stores (a+1) zs

def schedule (p d : ℕ) (A : Basis m n) :=
  reads p (fields A) ++ stores d (pack (output A))

theorem stores_length (d : ℕ) (xs : List ℤ) : (stores d xs).length = xs.length := by
  induction xs generalizing d with
  | nil => rfl
  | cons z xs ih => simp [stores, ih]

theorem schedule_length (p d : ℕ) (A : Basis m n) :
    (schedule p d A).length = 2*(m*n) + 2*count m n (Grid.entryBits A) := by
  rw [schedule, List.length_append, stores_length, pack_length, output_length, reads,
    List.length_map, List.length_reverse, List.length_range, fields_length]

theorem stores_get (d : ℕ) (hi : i < xs.length) :
    (stores d xs)[i]'(by rwa [stores_length]) = .write (d+i) xs[i] := by
  induction xs generalizing d i with
  | nil => simp at hi
  | cons z xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simpa [stores, Nat.add_assoc, Nat.add_comm 1] using ih (d+1) (Nat.lt_of_succ_lt_succ hi)

theorem reads_get (p : ℕ) (hi : i < xs.length) :
    (reads p xs)[xs.length-1-i]'(by simp [reads]; omega) = .read (p+i) xs[i] := by
  simp [reads, List.getElem_reverse, show xs.length-1-(xs.length-1-i) = i by omega,
    readAt, sourceWord_eq hi]

theorem stores_drop (d : ℕ) (A : Basis m n) (hi : i < (output A).length) :
    stores (d+2*i) (pack ((output A).drop i)) =
      (emitLog (d+2*i) (term m n (Grid.entryBits A) i)).filterMap id ++
      stores (d+2*(i+1)) (pack ((output A).drop (i+1))) := by
  rw [List.drop_eq_getElem_cons hi, output_at A hi, show d+2*(i+1) = d+2*i+1+1 by omega]
  rfl

theorem fill_stores (d : ℕ) (A : Basis m n) :
    (fillLog m n (Grid.entryBits A) d).filterMap id = stores d (pack (output A)) := by
  let g := Grid.entryBits A
  let N := last m n g
  have len : (output A).length = N+1 := output_length A
  have loop (j : ℕ) (hj : j ≤ N) :
      (Edge.loopLog (moreLog m n g d) j hj).filterMap id =
        stores (d+2*(N-j+1)) (pack ((output A).drop (N-j+1))) := by
    induction j with
    | zero =>
      rw [Nat.sub_zero, ← len, List.drop_length]
      rfl
    | succ j ih =>
      rw [Edge.loopLog, List.filterMap_append, List.filterMap_append, List.filterMap_append,
        ih (Nat.le_of_succ_le hj), show N-(j+1)+1 = N-j by omega,
        stores_drop d A (by omega : N-j < (output A).length)]
      rfl
  have tail := loop N le_rfl
  rw [Nat.sub_self] at tail
  have head := stores_drop d A (by omega : 0 < (output A).length)
  rw [List.drop_zero, Nat.mul_zero, Nat.add_zero] at head
  rw [fillLog, List.filterMap_append, tail, head]
  rfl

theorem kernel_traffic (lay : Layout W m n (Grid.entryBits A) p d)
    (args : Args m n p d s) (data : WordsAt s p (fields A)) :
    Traffic W text s (ticks m n (Grid.entryBits A)) (writes d (count m n (Grid.entryBits A)))
      (Result A p d) (schedule p d A) := by
  have next (v : Memory) (fr : SameOutside prepWrites s v)
      (head : Header m n (Grid.entryBits A) v) :
      Traffic W fillText v (fillTicks (last m n (Grid.entryBits A)))
        (fillWrites d (count m n (Grid.entryBits A))) (Filling m n (Grid.entryBits A) d 0)
        (stores d (pack (output A))) := by
    obtain ⟨⟨z, path, out⟩, obs⟩ := fill_exact lay.dstHigh lay.dstEnd lay.fit head
      ((fr 212 (by decide)).trans args.dest)
    exact ⟨z, _, by rw [fillLog_length]; exact path, (fillLog_length ..).le,
      out, obs, fill_stores d A⟩
  have path := (prepare_traffic A lay.srcHigh lay.srcEnd lay.fit args data).seq next
  exact path.mono (Finset.Subset.refl _) le_rfl fun _ fr => result_of_fill lay args data fr

/-- Payload widths for the actual indirect operations, including loads. -/
def transferFits (b : ℕ) : Access → Prop
  | .read _ z | .write _ z => bits z ≤ b

theorem packed_bound {b : ℕ} {qs : List Grid.Width}
    (h : ∀ q ∈ qs, q.1.size ≤ b ∧ q.2.size ≤ b) : ∀ z ∈ pack qs, bits z ≤ b := by
  induction qs with
  | nil => simp [pack]
  | cons q qs ih =>
    change ∀ z ∈ (q.1:ℤ) :: (q.2:ℤ) :: pack qs, bits z ≤ b
    rw [List.forall_mem_cons, List.forall_mem_cons]
    exact ⟨(h q (by simp)).1, (h q (by simp)).2, ih fun a ha => h a (List.mem_cons_of_mem q ha)⟩

theorem output_bound (A : Basis m n) :
    ∀ z ∈ pack (output A), bits z ≤ wordBound m n (Grid.entryBits A) := by
  apply packed_bound
  intro q h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  rw [output_at A hi]
  exact term_fits (Nat.le_of_lt_succ (hi.trans_eq (output_length A)))

theorem schedule_bound (p d : ℕ) (A : Basis m n) :
    ∀ e ∈ schedule p d A, transferFits (wordBound m n (Grid.entryBits A)) e := by
  rw [schedule, List.forall_mem_append]
  constructor
  · intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    have lt := List.mem_range.mp (List.mem_reverse.mp hi)
    rw [readAt, sourceWord_eq lt]
    exact (widest_le.mp (fields_bits A).le _ (List.getElem_mem lt)).trans (by unfold wordBound; omega)
  · intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    have lt := hi.trans_eq (stores_length ..)
    rw [stores_get d lt]
    exact output_bound A _ (List.getElem_mem lt)

#print axioms schedule
#print axioms fill_stores
#print axioms kernel_traffic

end CVPRelease.GridRAM
