import ExactCVP.ReleaseTinyScanRelocate

/-! # Exact charges, sparse space and preservation throughout the run -/

namespace CVPRelease.TinyScan

open LinftySVP.Algorithm (Memory bits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table Vec digits solve)
open Tiny (leafCount)
open ScoreRAM (Traced)
open Edge (RowAt TableAt ExactRun Observed Log)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)

variable {W : Window} {p : Ports} {n w a j L : ℕ} {C : Table n} {b : Vec n}
  {P : Program} {s z : State}

open LinftySVP.Algorithm (instructionCost)
open DigitRAM (Ledger WordTrace)

/-- Additional sparse memory suffices even if every output slot was absent
from the input. Old words need no magnitude bound. -/
def extraSpace (p : Ports) (n w : ℕ) :=
  (22 + (n + leafCount n * n)) * (addressWidth p n 102 + dataBits p n w 102 + 1)

theorem Execution.prefix_space (e : Execution W L p w C b P s z)
    (l : Separate p n) (tr : WordTrace P s (ticks n) (dataBits p n w 102))
    (j : ℕ) (hj : j ≤ ticks n) (v : State) (hv : v ∈ (run P j s).support) :
    LinftySVP.Algorithm.space v.mem ≤ LinftySVP.Algorithm.space s.mem + extraSpace p n w := by
  unfold extraSpace
  rw [← space n l.high]
  apply DigitRAM.space_of_changes
  intro x
  by_cases hit : x ∈ writes p n
  · rcases tr.changed j hj v hv x with old | small
    · exact .inl old
    refine .inr ⟨hit, ?_, small⟩
    have hi := l.high
    have : p.free + n ≤ stop p n := cursor_low ..
    rw [mem_writes, mem_low] at hit
    exact (Nat.size_le_size (show x ≤ max (stop p n) 102 by omega)).trans (address_le ..)
  · exact .inl (e.frame j hj v hv x hit)

theorem Execution.peak_bound (e : Execution W L p w C b P s z)
    (l : Separate p n) (tr : WordTrace P s (ticks n) (dataBits p n w 102))
    {states ops} (ledger : Ledger P s z (ticks n) states ops) :
    z.peak ≤ max s.peak (LinftySVP.Algorithm.space s.mem + extraSpace p n w) := by
  suffices ∀ k ≤ ticks n, (states k).peak ≤
      max s.peak (LinftySVP.Algorithm.space s.mem + extraSpace p n w) by
    rw [← ledger.finish]
    exact this _ le_rfl
  intro k hk
  induction k with
  | zero => rw [ledger.start]; exact le_max_left ..
  | succ k ih =>
    have bound := e.prefix_space l tr (k+1) hk _ (ledger.support hk)
    rw [ledger.next k hk] at bound ⊢
    exact max_le (ih (by omega)) (bound.trans (le_max_right ..))

structure Resources (p : Ports) (n w : ℕ) (P : Program) (s z : State) : Prop where
  inside : Inside P s.pc s (ticks n)
  words : WordTrace P s (ticks n) (dataBits p n w 102)
  cost : ∃ states ops, Ledger P s z (ticks n) states ops ∧
    z.time = s.time + ∑ j ∈ Finset.range (ticks n), instructionCost (states j).mem (ops j)
  peak : z.peak ≤ max s.peak (LinftySVP.Algorithm.space s.mem + extraSpace p n w)
  memory : ∀ j ≤ ticks n, ∀ v ∈ (run P j s).support,
    LinftySVP.Algorithm.space v.mem ≤ LinftySVP.Algorithm.space s.mem + extraSpace p n w

theorem Execution.resources (e : Execution W L p w C b P s z)
    (l : Separate p n) (h : Input p C b s.mem) (f : Fits w C b)
    (live : s.halted = false) (code : At P s.pc (program s.pc)) : Resources p n w P s z := by
  obtain ⟨words, inside⟩ := word_safe l h f live code
  obtain ⟨states, ops, ledger⟩ := words.ledger e.span.run
  have cost := ledger.time _ le_rfl
  rw [ledger.finish] at cost
  exact ⟨inside, words, ⟨states, ops, ledger, cost⟩, e.peak_bound l words ledger,
    e.prefix_space l words⟩

/-- Applies even to a state in the middle of a clear or solve. -/
theorem Execution.protected (e : Execution W L p w C b P s z)
    (l : Separate p n) (h : Input p C b s.mem)
    (j : ℕ) (hj : j ≤ ticks n) (v : State) (hv : v ∈ (run P j s).support) :
    TableAt v.mem p.matrix C ∧ RowAt v.mem p.target b ∧
    (∀ x, 240 ≤ x → x ≤ 255 → v.mem x = s.mem x) ∧
    (∀ x, 256 < x → x < p.free → v.mem x = s.mem x) ∧
    (∀ x, stop p n ≤ x → v.mem x = s.mem x) := by
  have frame := e.frame j hj v hv
  have : p.free + n ≤ stop p n := cursor_low ..
  have := l.high
  exact ⟨matrix_keep l frame h.matrix, target_keep l frame h.target,
    fun x lo hi => preserved frame x (.inl ⟨lo,hi⟩) l.high,
    fun x lo hi => preserved frame x (.inr ⟨lo,.inl hi⟩) l.high,
    fun x lo => preserved frame x (.inr ⟨by omega,.inr lo⟩) l.high⟩

#print axioms Execution.protected
#print axioms Execution.resources

end CVPRelease.TinyScan
