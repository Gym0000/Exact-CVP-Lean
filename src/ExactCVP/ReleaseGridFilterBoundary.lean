import ExactCVP.ReleaseGridFilterTwice

/-! # Boundary laws and fixtures with arbitrary old memory -/

namespace CVPRelease.GridFilter

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run run_add instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized)
open Spec (Basis)
open LevelReuse (Cache)
open Grid (Width)
open GridRAM (pack PairAt pairValue)
open ExpLoop (Exact)
open CVPBase (gsLengthSq)

variable {m n a p b d k j r : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {q : Width} {qs : List Width} {u v : Memory}
  {C : Cache n} {W : Window} {s z : State} {P : Program}

theorem zero_depth (A : Basis m n) (qs : List Width) : accepted A 0 qs = qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have ok : keep A 0 q = true := keep_iff.mpr (by omega)
    rw [accepted_cons, ih, piece, ite_eq_left ok]
    rfl

theorem too_deep (A : Basis m n) (qs : List Width) (h : n < 16*d) : accepted A d qs = [] := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have no : ¬keep A d q = true := mt keep_iff.mp (by have := lower_le A q; omega)
    rw [accepted_cons, ih, piece, ite_eq_right no]
    rfl

theorem equality (h : lower A q = 16*d) :
    piece A d q = [q] ∧ selectSteps A d q = 11 := by
  have ok : keep A d q = true := keep_iff.mpr h.ge
  rw [piece, selectSteps, ite_eq_left ok, ite_eq_left ok]
  exact ⟨rfl, rfl⟩

/-- Even when no row can pass, every row still receives a charged visit. -/
theorem all_rejected {L : ℕ} (h : Placed a C A p b d qs P s z L) (deep : n < 16*d) :
    z.mem 115 = 0 ∧ z.mem 212 = (b : ℤ) ∧ readback z.mem = [] ∧
      (∀ j ≤ fuel A d qs, ∀ v ∈ (run P j s).support, ∀ i, 257 ≤ i → v.mem i = s.mem i) ∧
      Timeline a C A p b d qs P s := by
  have count := h.result.count
  have frontier := h.result.frontier
  have len := h.result.length
  simp only [too_deep A qs deep, List.length_nil, Nat.mul_zero, Nat.add_zero, Nat.cast_zero]
    at count frontier len
  refine ⟨count, frontier, List.length_eq_zero_iff.mp len, ?_, h.timeline⟩
  intro j hj v hv i hi
  obtain ⟨_,_,_,_,_,below,above⟩ := h.preserved hj hv
  rcases lt_or_ge i b with l | l
  · exact below i hi l
  · exact above i (by simpa [dest, too_deep A qs deep] using l)

theorem empty_run (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (l : Layout a p b n 0) (h : Input a (cache D X y) p b d [] s.mem)
    (live : s.halted = false) (here : At P s.pc (program s.pc)) :
    ∃ z, run P 13 s = PMF.pure z ∧ z.pc = s.pc+158 ∧ z.halted = false ∧
      z.mem 115 = 0 ∧ z.mem 212 = (b : ℤ) ∧
      (∀ r, 257 ≤ r → z.mem r = s.mem r) := by
  obtain ⟨z, go⟩ := placed rep full hn l (by simp [Positive]) h live
  have r := go P here _ le_rfl
  obtain ⟨path, pc, alive⟩ := r.returned
  refine ⟨z, path, pc, alive, ?_, ?_, ?_⟩
  · simpa [accepted] using r.result.count
  · simpa [accepted] using r.result.frontier
  · intro i hi
    apply r.execution.frame
    apply away l.high
    simp only [accepted, List.filter_nil, List.length_nil]
    omega

theorem install (dirty : Memory) (b : ℕ) (xs : List ℤ) :
    ∃ v, WordsAt v b xs ∧ ∀ r, r < b ∨ b+xs.length ≤ r → v r = dirty r := by
  induction xs generalizing dirty b with
  | nil => exact ⟨dirty, wordsAt_nil dirty b, fun _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨u,tail,keep⟩ := ih (dirty.update b x) (b+1)
    refine ⟨u, wordsAt_cons.mpr ⟨?_, tail⟩, ?_⟩
    · rw [keep b (by omega)]
      simp
    · intro r hr
      rw [List.length_cons] at hr
      rw [keep r (by omega)]
      simp [Finsupp.update_apply, show r ≠ b by omega]

/-- Construct a true input, leaving every non-input word arbitrary.
Here the cache, grid and free area are adjacent. -/
theorem dirty_input (dirty : Memory) (a : ℕ) (ha : 257 ≤ a) (C : Cache n)
    (sc : 0 < C.denominator) (d e : ℕ) (qs : List Width) :
    let p := a+CacheRAM.cells n
    let b := p+2*qs.length
    ∃ u, Input a C p b d qs u ∧ u 121 = (e : ℤ) ∧
      ∀ r, r ∉ ({205,210,110,111,120,121,212} : Finset ℕ) → r < a ∨ b ≤ r → u r = dirty r := by
  intro p b
  let v := ((((((dirty.update 205 n).update 210 a).update 110 p).update 111 qs.length).update
    120 d).update 121 e).update 212 b
  obtain ⟨u, data, keep⟩ := install v a (CacheRAM.words C ++ pack qs)
  rw [ShearRAM.words_append, CacheRAM.words_length] at data
  rw [List.length_append, CacheRAM.words_length, GridRAM.pack_length] at keep
  have fresh (r : ℕ) (hr : r ≤ 256) : u r = v r := keep r (by omega)
  refine ⟨u, ⟨⟨?_, ?_, AdjCheck.of_words sc data.1, data.2⟩,
    ⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · rw [fresh 205 (by decide)]; simp [v, Finsupp.update_apply]
  · rw [fresh 210 (by decide)]; simp [v, Finsupp.update_apply]
  · rw [fresh 110 (by decide)]; simp [v, Finsupp.update_apply]
  · rw [fresh 111 (by decide)]; simp [v, Finsupp.update_apply]
  · rw [fresh 120 (by decide)]; simp [v, Finsupp.update_apply]
  · rw [fresh 212 (by decide)]; simp [v, Finsupp.update_apply]
  · rw [fresh 121 (by decide)]; simp [v, Finsupp.update_apply]
  · intro i hi hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [keep i (by unfold b p at hr; omega)]
    simp [v, Finsupp.update_apply, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1,
      hi.2.2.2.2.2.1, hi.2.2.2.2.2.2]

#print axioms empty_run
#print axioms equality
#print axioms all_rejected
#print axioms dirty_input

end CVPRelease.GridFilter
