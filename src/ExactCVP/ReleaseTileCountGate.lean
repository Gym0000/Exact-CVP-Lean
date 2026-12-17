import ExactCVP.ReleaseTileCountRun

/-! # Running the actual counter between the two budget tests -/

namespace CVPRelease.TileCount

open CVP.BlockSearch BudgetGate
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {w : Window} {d : Request} {m u : Memory} {b base p t : ℕ} {xs : Rows}

/-- The gate interface is discharged by reading the two row counts for each
group. In particular there is no incoming aggregate or bound on an aggregate. -/
theorem counts (r : Room w d.n (countBits b)) (hv : d.v < 2^b)
    (stream : d.pass = true → Stream w b m p base xs) :
    Counts w counter m d (countBits b) (total d.n d.v xs) (fuel d.n xs.length)
      (footprint p) := by
  rw [total_schedules]
  intro ok u fr ready
  have su := (stream ok).frame (fr.mono Finset.subset_union_left)
  exact (counter_schedules r hv ready su).result fun _ _ out => ⟨out.1, p, out.2.1⟩

/-- Direct instantiation of the supplied composition theorem. -/
theorem withCounter_run (r : Room w d.n (countBits b)) (fit : d.Fits b)
    (i : d.AtInput m) (stream : d.pass = true → Stream w b m p base xs) :
    Runs w (withCounter counter) m (ticks d.n + 1 + fuel d.n xs.length)
      (writes ∪ footprint p) (d.Result (total d.n d.v xs)) :=
  BudgetGate.withCounter_run r (widenFits fit) i (counts r fit.v stream)

/-- On first rejection the smaller input width and the bank suffice. -/
theorem reject_run (r : Room w d.n b) (fit : d.Fits b) (i : d.AtInput m)
    (fail : d.pass = false) :
    Runs w program m (firstTicks d.n + 4) writes
      (fun u => u 210 = 0 ∧ u 211 = 0 ∧ (∀ t, d.Result t u)) := by
  apply (BudgetGate.withCounter_reject (counter := counter) (t := 0) r fit i fail).result
  intro u _ out
  have off : u 211 = 0 := by simp [out.accepted, Request.answer_of_fail fail]
  exact ⟨by simp [out.bit, fail], off, fun t => ⟨out.toReady, by
    simp [off, Request.answer_of_fail fail]⟩⟩

def domain (pass : Bool) (p : ℕ) := if pass then writes ∪ footprint p else writes

def programFuel (pass : Bool) (n g : ℕ) :=
  if pass then ticks n + 1 + fuel n g else firstTicks n + 4

theorem programFuel_linear (pass : Bool) (n g : ℕ) :
    programFuel pass n g ≤ 54 * (n+g+1) := by
  cases pass with
  | true => exact program_linear n g
  | false => change firstTicks n + 4 ≤ _; unfold firstTicks; omega

/-- The two decisions, the unchanged descriptor, and the actual stored
word on every path that took the counter, even if the second test fails. -/
structure Report (d : Request) (p t : ℕ) (m z : Memory) : Prop extends d.Result t z where
  stored : d.pass = true → CountAt z p t
  descriptor : ∀ a, 200 ≤ a → a ≤ 209 → z a = m a
  data : ∀ a, 256 < a → (d.pass = true → a ≠ p) → z a = m a

theorem report_of_frame (out : d.Result t u) (stored : d.pass = true → CountAt u p t)
    (hp : d.pass = true → 256 < p) (fr : SameOutside (domain d.pass p) m u) :
    Report d p t m u := by
  refine ⟨out, stored, ?_, ?_⟩
  · intro a lo hi
    apply fr
    unfold domain
    split
    · next ok =>
      rw [Finset.mem_union, mem_writes, mem_footprint]
      have := hp ok
      omega
    · rw [mem_writes]
      omega
  · intro a high ne
    apply fr
    unfold domain
    split
    · next ok =>
      rw [Finset.mem_union, mem_writes, mem_footprint]
      have := ne ok
      omega
    · rw [mem_writes]
      omega

/-- Keep the witness for the store through the second gate. This gives a
stronger postcondition than the generic caller interface, which forgets p. -/
theorem taken_run (r : Room w d.n (countBits b)) (fit : d.Fits b) (i : d.AtInput m)
    (ok : d.pass = true) (s : Stream w b m p base xs) :
    Runs w program m (ticks d.n + 1 + fuel d.n xs.length) (writes ∪ footprint p)
      (fun u => d.Result (total d.n d.v xs) u ∧ CountAt u p (total d.n d.v xs)) := by
  have time : ticks d.n + 1 + fuel d.n xs.length =
      firstTicks d.n + (1 + (fuel d.n xs.length + secondTicks d.n)) := by
    unfold ticks
    omega
  have eq : writes ∪ footprint p = firstWrites ∪ (footprint p ∪ secondWrites) := by
    rw [writes, Finset.union_assoc, Finset.union_comm secondWrites]
  rw [time, eq, total_schedules]
  apply (first_run r (widenFits fit) i).seq
  intro a fr ready
  have yes : a 210 = 1 := by simp [ready.bit, ok]
  apply takeTrue (r := r[210]) (by change 0 < a 210; omega) r.bank
  · change bits (a 210) ≤ _
    rw [yes]
    exact r.small (x := 1) (by decide)
  have sa := s.frame (fr.mono Finset.subset_union_left)
  apply (counter_schedules r fit.v ready sa).seq
  rintro y _ ⟨after, count, _⟩
  exact (second_run r (widenFits fit) after (fun _ => count)).result
    fun _ frame out => ⟨out, (count.frame (frame.mono Finset.subset_union_right)).toCountAt⟩

/-- The same physical run returns the bits and the computed schedule
length. Its write set and instruction budget shrink on first rejection. -/
theorem program_run (r : Room w d.n (countBits b)) (fit : d.Fits b)
    (i : d.AtInput m) (stream : d.pass = true → Stream w b m p base xs) :
    Runs w program m (programFuel d.pass d.n xs.length) (domain d.pass p)
      (Report d p (total d.n d.v xs) m) := by
  have high : d.pass = true → 256 < p := fun ok => (stream ok).high
  cases h : d.pass with
  | false =>
    have small : Room w d.n b := ⟨r.bank, by have := r.width; unfold countBits at this; omega⟩
    apply (reject_run small fit i h).result
    rintro u fr ⟨_, _, out⟩
    exact report_of_frame (out _) (by simp [h]) high (by rw [h]; exact fr)
  | true =>
    apply (taken_run r fit i h (stream h)).result
    rintro u fr ⟨out, stored⟩
    exact report_of_frame out (fun _ => stored) high (by rw [h]; exact fr)

#print axioms counts
#print axioms withCounter_run
#print axioms reject_run
#print axioms taken_run
#print axioms program_run

end CVPRelease.TileCount
