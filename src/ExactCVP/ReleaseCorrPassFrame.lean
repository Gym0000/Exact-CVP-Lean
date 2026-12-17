import ExactCVP.ReleaseCorrPassRun

/-! # Write targets and the caller's frame, starting before initialization -/

namespace CVPRelease.CorrPass

open LinftySVP.Algorithm (Memory Program State run)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.RAM.Lib (rg WordsAt)
open RSA.RAM.Lib.Compose (mem_rg writePrefix_append writePrefix_mono)
open Spec (Basis Coeff)
open Correction (count)
open CorrInit (Config jointWrites mem_jointWrites)
open CorrBatch (Rows)

variable {m n a q k j N len e : ℕ} {p : Config} {B : Basis m n}
  {t : Fin m → ℚ} {us R : List (Coeff n)} {P : Program} {s y v z w : State}

/-- The last argument is a number of written words, not a capacity. -/
def footprint (p : Config) (N n q len : ℕ) :=
  jointWrites p N n ∪ rg 100 13 ∪ rg q len

theorem mem_footprint {i : ℕ} :
    i ∈ footprint p N n q len ↔ i < 30 ∨ i = 256 ∨
      (p.base ≤ i ∧ i < p.cp N n+n) ∨ (p.up n ≤ i ∧ i < p.up n+n) ∨
      (100 ≤ i ∧ i < 113) ∨ (q ≤ i ∧ i < q+len) := by
  simp only [footprint, Finset.mem_union, mem_jointWrites, mem_rg]
  omega

theorem prep_subset (h : CorrInit.Space p m n N) :
    prepWrites p N n ⊆ footprint p N n q len := by
  intro i hi
  rcases Finset.mem_union.mp hi with h₁ | h₂
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (h.zero_sub h₁))
  · rw [mem_rg] at h₂
    rw [mem_footprint]
    omega

theorem batch_subset :
    (params p B t us R e).footprint q len ⊆ footprint p (count us) n q len := by
  intro i hi
  rw [CorrBatch.Params.mem_footprint, CorrBatch.Params.arena, CorrFrame.footprint,
    Finset.mem_insert, CorrFrame.mem_body] at hi
  rw [mem_footprint]
  simp only [params, CorrBatch.params, Config.layout] at hi
  unfold Config.cp Config.coeff Config.desc at *
  omega

/-- Exact equality to the old memory on every protected interval.
Only the newly prepended zero row is excepted above the point. -/
structure Retained (p : Config) (m n N a q rows used : ℕ) (u w : Memory) : Prop where
  low : ∀ i, 30 ≤ i → i < 100 → w i = u i
  bank : ∀ i, 113 ≤ i → i < 256 → w i = u i
  gap : ∀ i, 257 ≤ i → i < p.base → (i < q ∨ q+used*n ≤ i) → w i = u i
  roots : ∀ i, a ≤ i → i < a+rows*n → w i = u i
  unused : ∀ i, q+used*n ≤ i → i < q+rows*n → w i = u i
  above : ∀ i, p.cp N n+n ≤ i → i ∉ rg (p.up n) n → w i = u i
  matrix : ∀ (i : Fin m) (j : Fin n),
    w (p.matrixBase+i.val*n+j.val) = u (p.matrixBase+i.val*n+j.val)
  target : ∀ i : Fin m, w (p.targetBase+i.val) = u (p.targetBase+i.val)
  moves : ∀ i, p.moveBase ≤ i → w i = u i

theorem retain {u w : Memory} {rows used : ℕ} (layout : CorrInit.Space p m n N)
    (buf : CorrBatch.Buffers p.base a q rows n) (short : used ≤ rows)
    (fr : SameOutside (footprint p N n q (used*n)) u w) :
    Retained p m n N a q rows used u w := by
  have lo := layout.high
  have bound := layout.bounds
  have base : p.base ≤ p.desc N := Nat.le_add_right ..
  have src := buf.input
  have dst := buf.output
  have top := buf.inputEnd
  have stop := buf.outputEnd
  have sep := buf.apart
  have out := Nat.mul_le_mul_right n short
  have prior (i : ℕ) (hi : 257 ≤ i) (lt : i < p.base) (free : i < q ∨ q+used*n ≤ i) :
      w i = u i := fr _ (by rw [mem_footprint]; omega)
  have tail (i : ℕ) (hi : p.cp N n+n ≤ i) (away : i ∉ rg (p.up n) n) :
      w i = u i := by
    rw [mem_rg] at away
    exact fr i (by rw [mem_footprint]; omega)
  refine ⟨fun i _ _ => fr i (by rw [mem_footprint]; omega),
    fun i _ _ => fr i (by rw [mem_footprint]; omega), prior,
    fun i _ _ => prior i (by omega) (by omega) (by omega),
    fun i h _ => prior i (by omega) (by omega) (.inr h), tail, ?_, ?_, ?_⟩
  · exact fun i j => tail _ (by have := layout.matrix; omega) (layout.matrixFree i j)
  · exact fun i => tail _ (by have := layout.target; omega) (layout.targetFree i)
  · exact fun i _ => tail _ (by omega) (by rw [mem_rg]; omega)

/-- A caller can choose any upper frontier, including one beyond arbitrary padding. -/
def CleanTail (frontier : ℕ) (u : Memory) : Prop := ∀ i, frontier ≤ i → u i = 0

namespace Execution

variable (r : Execution p B t us R a q P s y v z k)
include r

theorem writes : WritePrefix P s (prepTicks n+k)
    (footprint p (count us) n q ((CleanList.survivors B t us R p.cap).length*n)) := by
  rw [CleanList.survivors_eq]
  exact writePrefix_append r.front.law
    (writePrefix_mono r.prepWrites_host (prep_subset r.entry.raw.space))
    (writePrefix_mono r.batch.writes (batch_subset (p := p) (B := B) (t := t)
      (us := us) (R := R) (e := s.pc)))

theorem frame : SameOutside
    (footprint p (count us) n q ((CleanList.survivors B t us R p.cap).length*n)) s.mem z.mem :=
  r.writes.frame _ le_rfl z r.supported

theorem retained (le : j ≤ prepTicks n+k) (hw : w ∈ (run P j s).support) :
    Retained p m n (count us) a q R.length
      (CleanList.survivors B t us R p.cap).length s.mem w.mem :=
  retain r.entry.raw.space r.entry.buffers (List.length_filterMap_le ..) (r.writes.frame j le w hw)

theorem clean_tail {frontier : ℕ} (endMoves : p.moveBase ≤ frontier)
    (clean : CleanTail frontier s.mem) (le : j ≤ prepTicks n+k) (hw : w ∈ (run P j s).support) :
    CleanTail frontier w.mem :=
  fun i hi => ((r.retained le hw).moves i (endMoves.trans hi)).trans (clean i hi)

/-- All four source arrays retain their actual input values at every tick. -/
theorem sources (le : j ≤ prepTicks n+k) (hw : w ∈ (run P j s).support) :
    Rows w.mem a R ∧ Rows w.mem p.moveBase us ∧
    WordsAt w.mem p.matrixBase (CorrInit.clearedMatrix B t) ∧
    WordsAt w.mem p.targetBase (CorrInit.clearedTarget B t) := by
  have keep := r.retained le hw
  have raw := r.entry.raw
  refine ⟨r.entry.roots.keep keep.roots, ?_, Edge.tableAt_iff_words.mp ?_,
    Edge.rowAt_iff_words.mp ?_⟩
  · exact fun i x hi l => (keep.moves _ (by omega)).trans (raw.moves i x hi l)
  · exact fun i l => (keep.matrix i l).trans (raw.matrix i l)
  · exact fun i => (keep.target i).trans (raw.target i)

/-- During the batch even the freshly inserted zero row and the descriptor
are stable, and the three adapted registers continue to describe the input. -/
theorem batch_fixed (le : j ≤ k) (hw : w ∈ (run P (prepTicks n+j) s).support) :
    CorrBatch.Args a R.length q w.mem ∧
    WordsAt w.mem (p.desc (count us)) (CorrInit.descriptorWords p m n (count us)) ∧
    ∀ i, p.cp (count us) n+n ≤ i → w.mem i = v.mem i := by
  rw [r.resume] at hw
  obtain ⟨desc, args, _⟩ := r.batch.fixed le hw
  refine ⟨args, ?_, (r.batch.frame_both le hw).2.2⟩
  intro i
  have lt : i.val < 8 := i.isLt
  exact (desc i.val (by omega)).trans (r.front.output.installed.contents.2.1 i)

end Execution

#print axioms Execution.writes
#print axioms Execution.retained
#print axioms Execution.sources
#print axioms Execution.batch_fixed
#print axioms Execution.clean_tail

end CVPRelease.CorrPass
