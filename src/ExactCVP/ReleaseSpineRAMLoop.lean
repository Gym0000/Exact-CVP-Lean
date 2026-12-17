import ExactCVP.ReleaseSpineRAMRound

/-! # One loop with exact duration, frame and physical write prefix -/

namespace CVPRelease.SpineRAM

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open CVPBase (gsLengthSq)
open GramCore (Data Column)
open GramRebase (cache)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction)
open WindowStep (Input inputBits)
open NextNorm (pack entryBits payloadBits Handoff FrameCall)
open Spine (Frame plan)

variable {m n a d b j k l L F : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v w : Memory}
  {C : Cache n} {W : Window} {sq : Fin n → ℚ} {f g : Frame n} {fs : List (Frame n)}
  {entry z : State} {P : Program}

/-- A natural sum without the proof dependencies of the generic additive
monoid instance. This keeps the instruction counter axiom-free. -/
def total (xs : List ℕ) := xs.foldr Nat.add 0

theorem total_eq (xs : List ℕ) : total xs = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.sum_cons, ← ih]
    rfl

/-- Mathematical instruction counts, never supplied as a loop counter. -/
def spent (sq : Fin n → ℚ) (C : Cache n) (p : Fraction) : List (Frame n) → ℕ
  | [] => 0
  | f :: rest => roundFuel sq C f p +
      total (rest.map fun g => roundFuel sq C g (pack g.variance))

def loopFuel (sq : Fin n → ℚ) (C : Cache n) (p : Fraction) (fs : List (Frame n)) :=
  spent sq C p fs + 3

def fuel (sq : Fin n → ℚ) (s : ℚ) (C : Cache n) (p : Fraction) :=
  2 + loopFuel sq C p (plan sq s n)

theorem loopFuel_single (sq : Fin n → ℚ) (C : Cache n) (p : Fraction) (f : Frame n) :
    loopFuel sq C p [f] = roundFuel sq C f p + 3 := by simp [loopFuel, spent, total_eq]

theorem loopFuel_cons (sq : Fin n → ℚ) (C : Cache n) (p : Fraction)
    (f g : Frame n) (fs : List (Frame n)) :
    loopFuel sq C p (f::g::fs) = roundFuel sq C f p + loopFuel sq C (pack g.variance) (g::fs) := by
  simp [loopFuel, spent, total_eq, Nat.add_assoc]

/-- The back edge is the exact compiler update to cell 256. An open
iteration passes the actual memory to the next occurrence of the same body. -/
inductive Walk (W : Window) (a d : ℕ) (sq : Fin n → ℚ) (s : ℚ) (C : Cache n) (b : ℕ) :
    ℕ → Fraction → List (Frame n) → Memory → Memory → Prop
  | last {j : ℕ} {p : Fraction} {f : Frame n} {u z : Memory} (one : Round W a d j sq s C b f p u z)
      (stop : f.result.variance = none) :
      Walk W a d sq s C b j p [f] u ((z.update ctl 1).update ctl 1)
  | more {j : ℕ} {p : Fraction} {f g : Frame n} {fs : List (Frame n)} {u z v : Memory}
      (one : Round W a d j sq s C b f p u z)
      (edge : Spine.Follows f g)
      (rest : Walk W a d sq s C b (j+1) (pack g.variance) (g::fs) (z.update ctl 1) v) :
      Walk W a d sq s C b j p (f::g::fs) u v

/-- Induction on completeness, with no fuel-exhaustion case. The first
cut need not remove even one column. -/
theorem walk (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (lay : Layout a d n) (fam : Family (gsLengthSq A) s (cache D X y) b)
    (chain : Spine.Trace (gsLengthSq A) n fs) :
    ∀ {j p f u}, fs.head? = some f → (∀ g ∈ fs, g ∈ plan (gsLengthSq A) s n) →
      j + fs.length ≤ n+1 → Admissible (gsLengthSq A) s (cache D X y) b f p →
      Ready a d j (cache D X y) f p u →
      ∃ v, Walk (window a d n (entryBits (cache D X y) b)) a d (gsLengthSq A) s
        (cache D X y) b j p fs u v := by
  induction chain with
  | @last f ctx stop =>
    intro j p f' u hd _ len legal rd
    obtain rfl : f = f' := Option.some.inj hd
    simp only [List.length_cons, List.length_nil] at len
    obtain ⟨z, one⟩ := round_trace rep full lay fam legal (by omega : j ≤ n) rd
    exact ⟨_, .last one stop⟩
  | @more f g fs ctx edge tail ih =>
    intro j p f' u hd sub len legal rd
    obtain rfl : f = f' := Option.some.inj hd
    rw [List.length_cons] at len
    obtain ⟨z, one⟩ := round_trace rep full lay fam legal (by omega : j ≤ n) rd
    have sub' : ∀ x ∈ g::fs, x ∈ plan (gsLengthSq A) s n :=
      fun x hx => sub x (List.mem_cons_of_mem _ hx)
    obtain ⟨v, more⟩ := ih rfl sub' (by omega : j+1+(g::fs).length ≤ n+1)
      (fam.calls g (sub' g List.mem_cons_self)) (one.next g edge)
    exact ⟨v, .more one edge more⟩

theorem Round.start (h : Round W a d j sq s C b f p u v) :
    Ready a d j C f p u ∧ Admissible sq s C b f p := by
  obtain ⟨_, _, wr, _⟩ := h.stages
  exact ⟨wr.ready, wr.legal⟩

theorem Round.final_flag (h : Round W a d j sq s C b f p u v)
    (stop : f.result.variance = none) : v 55 = 1 := by
  obtain ⟨_, _, wr, arm⟩ := h.stages
  rw [arm.path.frame 55 (by rw [mem_arm]; omega), wr.flag, stop]
  rfl

theorem loop_done (reg : 256 < W.hi) (off : u 219 = 0) {E : Finset ℕ} (c : ctl ∈ E) :
    Trace W E loop u (u.update ctl 1) 3 := by
  have no : ¬0 < u 219 := by omega
  have width : bits (u 219) ≤ (W.env 0).width := by rw [off]; exact Nat.zero_le _
  exact ⟨Steps.whileDone (r := r[219]) no reg width, (SameOutside.refl E u).update c 1,
    prefixIn_whileDone (r := r[219]) no c⟩

theorem loop_more {E : Finset ℕ} (reg : 256 < W.hi) (on : u 219 = 1) (c : ctl ∈ E)
    (one : Trace W E body u v k) (tail : Trace W E loop (v.update ctl 1) w l) :
    Trace W E loop u w (1+k+2+l) := by
  have yes : 0 < u 219 := by omega
  have width : bits (u 219) ≤ (W.env 0).width := by rw [on]; exact WarmTargets.one_width W
  exact ⟨Steps.whileMore (r := r[219]) yes reg width one.steps tail.steps,
    (one.frame.update c 1).trans tail.frame,
    prefixIn_whileMore (r := r[219]) yes c one.steps one.writes tail.writes⟩

theorem head_subset (d j k : ℕ) : writes (top d j) 1 ⊆ writes (top d j) (k+1) := by
  intro r h
  rw [mem_writes] at h ⊢
  exact h.imp_right (fun ht => by unfold top at *; omega)

theorem tail_subset (d j k : ℕ) : writes (top d (j+1)) k ⊆ writes (top d j) (k+1) := by
  intro r h
  rw [mem_writes] at h ⊢
  exact h.imp_right (fun ht => by unfold top at *; omega)

theorem row_later (high : 257 ≤ d) (row : WordsAt u (top d j) (record f p))
    (fr : SameOutside (writes (top d (j+1)) k) u v) : WordsAt v (top d j) (record f p) := by
  apply wordsAt_frame row fr
  rw [Finset.disjoint_left, record_length]
  intro r hr h
  rw [mem_writes, top_succ] at hr
  rw [mem_rg] at h
  rcases hr with low | hit
  · have := bank_low low
    unfold top at h; omega
  · omega

structure Finished (W : Window) (d j : ℕ) (sq : Fin n → ℚ) (C : Cache n)
    (b : ℕ) (p : Fraction) (fs : List (Frame n)) (u v : Memory) : Prop where
  path : Trace W (writes (top d j) fs.length) loop u v (loopFuel sq C p fs)
  bound : loopFuel sq C p fs ≤ fs.length*(NextNorm.stepBudget n (entryBits C b)+34)+3
  rows : Stored v (top d j) p fs
  cursor : v 217 = (top d (j+fs.length) : ℤ)
  count : v 218 = ((j+fs.length : ℕ) : ℤ)
  off : v 219 = 0
  flag : v 55 = 1

theorem Walk.finish (h : Walk W a d sq s C b j p fs u v)
    (high : 257 ≤ d) (reg : 256 < W.hi) : Finished W d j sq C b p fs u v := by
  induction h with
  | @last j p f u z one stop =>
    have off := (one.terminal stop).2.1
    have zero : (z.update ctl 1) 219 = 0 := by
      simp [show ctl = 256 from rfl, Finsupp.update_apply, off]
    have path := loop_more reg one.start.1.more (ctrl _ _) one.path
      (loop_done reg zero (ctrl _ _))
    have width := one.start.2.bound
    have keep : SameOutside (writes (top d (j+1)) 0) z ((z.update ctl 1).update ctl 1) :=
      ((SameOutside.refl _ z).update (ctrl _ _) 1).update (ctrl _ _) 1
    refine ⟨?_, ?_, Stored.single (row_later high one.row keep), ?_, ?_, ?_, ?_⟩
    · rw [loopFuel_single]; exact path
    · rw [loopFuel_single, List.length_cons, List.length_nil, Nat.one_mul]
      exact Nat.add_le_add_right width 3
    · simp [show ctl = 256 from rfl, Finsupp.update_apply, one.cursor]
    · simp [show ctl = 256 from rfl, Finsupp.update_apply, one.count]
    · simp [show ctl = 256 from rfl, Finsupp.update_apply, off]
    · simp [show ctl = 256 from rfl, Finsupp.update_apply, one.final_flag stop]
  | @more j p f g fs u z v one edge rest ih =>
    let next := (g::fs).length
    have path := loop_more reg one.start.1.more (ctrl _ _)
      (one.path.mono (head_subset d j next)) (ih.path.mono (tail_subset d j next))
    have fr := ((SameOutside.refl _ z).update (ctrl (top d (j+1)) next) 1).trans ih.path.frame
    have row := row_later high one.row fr
    have later := ih.rows
    rw [top_succ] at later
    have len : j+(f::g::fs).length = (j+1)+(g::fs).length := by rw [List.length_cons]; omega
    refine ⟨?_, ?_, Stored.cons row later, by rw [len]; exact ih.cursor,
      by rw [len]; exact ih.count, ih.off, ih.flag⟩
    · rw [loopFuel_cons]; exact path
    · rw [loopFuel_cons, List.length_cons, Nat.succ_mul]
      have := one.start.2.bound
      have := ih.bound
      omega

#print axioms spent
#print axioms loopFuel
#print axioms fuel
#print axioms walk
#print axioms Walk.finish

end CVPRelease.SpineRAM
