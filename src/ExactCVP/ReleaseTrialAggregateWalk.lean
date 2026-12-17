import ExactCVP.ReleaseTrialAggregateTable

/-!
# One table followed by the real chronological plan

Both views of the law use the original movement memory. The trace
starts in the state after the table. The total physical charge also
includes the table, exactly once.
-/
namespace CVPRelease.TrialAggregate

open CVP.Parameters (Schedule Cost Fits HasRate alpha)
open LinftySVP.Algorithm (Program State run)
open Spec (Basis Coeff cvpBits)
open Greedy (replay)
open TrialFold (plan)
open TurnTable (Request read)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)

variable {m n L X Y f : ℕ} {c : Schedule} {A B : Basis m n}
    {s z : State} {P : Program} {x : Greedy.Tapes n} {q : Policy}
    {t : Fin m → ℚ} {us : List (Coeff n)} {which : List Request → Port} {last : Port}

theorem Built.trace (h : Built c A L P s z X Y f)
    {p : ℕ → Port} {states : ℕ → State} {ticks room pay : ℕ → ℕ}
    (entry : states 0 = z) (port : p 0 = .main)
    (tr : Trace P q n L (read z.mem) p states ticks room pay) :
    ∀ i ≤ (read z.mem).length + 1,
      Prefix P c q (initial c) n L p states ticks room pay i := by
  apply tr.prefixes h.cap
  rw [frontier,entry,port]
  exact h.start

/-- Prepending the table preserves the joint distribution. In particular
it adds exactly its known tick count to each supported exit. -/
theorem Built.prepend {α : Type} {law : PMF α} {out : α → State → Prop}
    {μ : PMF (Exit α)} (h : Built c A L P s z X Y f)
    (path : Stage P z (price c q (initial c) n L) law out μ) :
    Stage P s (combined c q s.pc n L) law out
      (μ.map (Exit.after (TurnTable.ticks (lowCount A c) (highCount A c) (copies c n)))) := by
  refine ⟨(path.segment.prepend h.placed.law).weaken
    (Nat.add_le_add_right h.fuel _), ?_, ?_⟩
  · rw [PMF.map_comp]; exact path.law
  · intro y hy
    obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    obtain ⟨post,time⟩ := path.post w hw
    exact ⟨post,(time.trans (Nat.add_le_add_right h.path.time _)).trans_eq (Nat.add_assoc ..)⟩

/-- The real pointer triples recover the same action law as the two
arrays of the resident gate, with the same order of draws and ties. -/
theorem Built.reference (ready : Positions.Ready c B t x us s)
    (h : Built c (replay B x n).basis L P s z X Y f)
    (Z : Program) (T : ℕ → ℕ) (b : TrialFold.Fees)
    (input : TrialFold.Ready n) (finish : TrialFold.End n) :
    let A := (replay B x n).basis
    (plan P A t s.mem z.mem (GridSolve.search A t c Z T) b input finish).reference
      (read z.mem) none = Positions.walk A t s.mem c Z T := by
  intro A
  have tab := h.placed.out
  rw [lowCount, highCount, ← TurnTable.accepted_length, ← TurnTable.accepted_length] at tab
  rw [TrialFold.reference,tab.laws h.left h.right,TurnTable.accepted_eq,
    TurnTable.accepted_eq,Positions.walk,Positions.actual,ready.low,ready.high,
    ready.samples.2.trials,Int.toNat_natCast]
  rfl

/-- Local physical obligations for a particular fold site. The close
pays its own price and leads to the caller's chosen postcondition. -/
def Visits (q : Policy) (L : ℕ) (P : Program) (s z : State) (A : Basis m n)
    (t : Fin m → ℚ) (c : Schedule) (Z : Program) (T : ℕ → ℕ)
    (which : List Request → Port) (last : Port) (finish : TrialFold.End n) : Prop :=
  which (read z.mem) = .main ∧
  ∃ input : TrialFold.Ready n, input (read z.mem) none z ∧
    Turns q n L which last (plan P A t s.mem z.mem
      (GridSolve.search A t c Z T) (q.price.fees n L) input finish)

theorem Built.walk {Z : Program} {T : ℕ → ℕ} {finish : TrialFold.End n}
    (ready : Positions.Ready c B t x us s)
    (h : Built c (replay B x n).basis L P s z X Y f)
    (visits : Visits q L P s z (replay B x n).basis t c Z T which last finish) :
    let A := (replay B x n).basis
    let law := Positions.walk A t s.mem c Z T
    let k := TurnTable.ticks (lowCount A c) (highCount A c) (copies c n)
    ∃ μ, Recorded P q n L which last (read z.mem) z (price c q (initial c) n L)
      law finish μ ∧ Stage P s (combined c q s.pc n L) law finish (μ.map (Exit.after k)) ∧
      ∀ y ∈ μ.support, (cursor last y.state).size ≤ width c q (initial c) n L ∧
        cursor last y.state ≤ cursor .main z + growth c q (initial c) n L ∧
        y.ticks ≤ price c q (initial c) n L ∧ y.state.time ≤ z.time + price c q (initial c) n L := by
  intro A law k
  obtain ⟨port,input,entry,turns⟩ := visits
  have start : (cursor (which (read z.mem)) z).size ≤ initial c n L := by
    rw [port]; exact h.start
  obtain ⟨μ,recorder⟩ := turns.execute (a := none) (s := z) entry h.cap start
  rw [h.reference ready] at recorder
  refine ⟨μ,recorder,h.prepend recorder.1,?_⟩
  intro y hy
  have bounds := (recorder.2 y hy).bounds h.cap start
  rw [port] at bounds
  exact bounds

#print axioms Built.trace
#print axioms Built.prepend
#print axioms Built.reference
#print axioms Built.walk

end CVPRelease.TrialAggregate
