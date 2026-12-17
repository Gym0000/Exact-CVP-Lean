import ExactCVP.ReleaseSpineRAMSelect

/-! # Returning calls, committed records and the two control paths -/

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

open LinftySVP.Algorithm.Structured.Op (instruction)

def armWrites : Finset ℕ := NextNorm.reloadWrites ∪ {219,256}

theorem mem_arm {r : ℕ} : r ∈ armWrites ↔
    (211 ≤ r ∧ r ≤ 213) ∨ r = 219 ∨ r = 256 := by
  simp only [armWrites, NextNorm.reloadWrites, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton]
  omega

theorem arm_sub (d k : ℕ) : armWrites ⊆ writes d k := by
  intro r h
  rw [mem_arm] at h
  rw [mem_writes, mem_bank, NextNorm.mem_writes]
  omega

def armFuel (f : Frame n) := if f.result.variance.isSome then 6 else 2

def bodyFuel (sq : Fin n → ℚ) (C : Cache n) (f : Frame n) (p : Fraction) :=
  selectFuel sq C f p + (19 + armFuel f)

/-- The guard and back edge belong to the same iteration, including the
terminal one. Only the final failed guard is charged separately. -/
def roundFuel (sq : Fin n → ℚ) (C : Cache n) (f : Frame n) (p : Fraction) :=
  1 + bodyFuel sq C f p + 2

theorem Admissible.bound (legal : Admissible sq s C b f p) :
    roundFuel sq C f p ≤ NextNorm.stepBudget n (entryBits C b) + 34 := by
  have := legal.duration
  unfold roundFuel bodyFuel armFuel
  split <;> omega

structure Written (W : Window) (a d j : ℕ) (sq : Fin n → ℚ) (s : ℚ) (C : Cache n)
    (b : ℕ) (f : Frame n) (p : Fraction) (u v w : Memory) : Prop where
  ready : Ready a d j C f p u
  legal : Admissible sq s C b f p
  selected : Selected W a sq s C b f p u v
  savePath : Trace W (saveWrites (top d j)) save v w 19
  quiet : Quiet save v 19
  row : WordsAt w (top d j) (record f p)
  cursor : w 217 = (top d (j+1) : ℤ)
  count : w 218 = ((j+1 : ℕ) : ℤ)
  more : w 219 = 1
  flag : w 55 = if f.result.variance.isSome then 0 else 1

theorem write_record (rep : GramRebase.Represents X y D A t)
    (full : LinearIndependent ℚ A.col) (lay : Layout a d n)
    (fam : Family (gsLengthSq A) s (cache D X y) b)
    (legal : Admissible (gsLengthSq A) s (cache D X y) b f p)
    (hj : j ≤ n) (rd : Ready a d j (cache D X y) f p u) :
    let C := cache D X y
    ∃ v w, Written (window a d n (entryBits C b)) a d j (gsLengthSq A) s C b f p u v w := by
  intro C
  let W := window a d n (entryBits C b)
  obtain ⟨v, h⟩ := select_trace (d := d) rep full lay.high fam legal rd.input
  have last : top d (n+1) ≤ W.hi := dest_room ..
  have hi : top d j+6 ≤ W.hi := by unfold top at *; omega
  have lo := lay.cursor j
  have keep (r : ℕ) (hr : 217 ≤ r ∧ r < 256) : v r = u r :=
    h.path.frame r (by rw [NextNorm.mem_writes]; omega)
  have one := (keep 219 (by decide)).trans rd.more
  obtain ⟨w, path, quiet, written, cursor, count⟩ :=
    save_trace lo hi (show j ≤ W.hi by unfold top at hi; omega)
      ((keep _ (by decide)).trans rd.cursor) ((keep _ (by decide)).trans rd.count) one h.small
  rw [h.words] at written
  rw [← top_succ] at cursor
  exact ⟨v, w, rd, legal, h, path, quiet, written, cursor, count,
    (path.frame 219 (by rw [mem_save]; omega)).trans one,
    (path.frame 55 (by rw [mem_save]; omega)).trans h.flag⟩

/-- A proper return is followed by a genuine three-instruction reload,
then the compiler's transfer. No data is supplied to the next iteration. -/
structure Reloaded (W : Window) (a : ℕ) (C : Cache n) (f : Frame n) (w z : Memory) : Prop where
  flag : w 55 = 0
  updated : ∃ x, Trace W NextNorm.reloadWrites NextNorm.reload w x 3 ∧ z = x.update ctl 1
  next : ∀ g, Spine.Follows f g → Input a g.start C (pack g.variance) z
  running : z 219 = 1

structure Arm (W : Window) (a : ℕ) (C : Cache n) (f : Frame n) (w z : Memory) : Prop where
  path : Trace W armWrites advance w z (armFuel f)
  closed : f.result.variance = none → Quiet advance w (armFuel f) ∧ z 219 = 0
  openCut : f.result.variance ≠ none → Reloaded W a C f w z

theorem arm_trace (lay : Layout a d n) (hj : j ≤ n) (fam : Family sq s C b)
    (saved : Written (window a d n (entryBits C b)) a d j sq s C b f p u v w) :
    ∃ z, Arm (window a d n (entryBits C b)) a C f w z := by
  let W := window a d n (entryBits C b)
  have space : 256 < W.hi := room ..
  cases e : f.result.variance with
  | none =>
    have flag : w 55 = 1 := by rw [saved.flag, e]; rfl
    have on : 0 < w 55 := by omega
    have width : bits (w 55) ≤ (W.env 0).width := by rw [flag]; exact WarmTargets.one_width W
    have put := Build.const_run (E := armWrites) (m := w) r[219] 0 space
      (by simp [mem_arm]) (Nat.zero_le _)
    refine ⟨w.update 219 0, ?_⟩
    have work := put.ifPos (r := r[55]) (b := NextNorm.reload) on space width
    refine ⟨?_, fun _ => ⟨?_, ?_⟩, fun ne => (ne e).elim⟩
    · rw [armFuel, e]; exact work
    · rw [armFuel, e]
      exact Quiet.ifPos (r := r[55]) (x := .atom (.const r[219] 0)) (y' := NextNorm.reload)
        on (by decide) (Quiet.atom _ (by
          intro q hq; simp [Named.Op.lower, instruction, memoryAddresses]; omega))
    · simp
  | some q =>
    have ctx := fam.context saved.legal.member
    have proper : f.finish < n := lt_of_le_of_ne (f.finish_le ctx.bounded)
      (fun eq => by rw [ctx.terminal.mpr eq] at e; contradiction)
    have hn := Nat.zero_lt_of_lt proper
    have out := after_save_output lay hj (saved.selected.invoke hn).2.1 saved.savePath.frame
    have pass := fam.pass hn saved.legal.member out
    obtain ⟨_, g, _, _, next⟩ := pass.proper proper
    have wide : payloadBits n b ≤ (W.env 0).width :=
      (le_max_right ..).trans ((le_max_right ..).trans (word_room a d n (entryBits C b)))
    obtain ⟨x, go, input, fr, pre⟩ := NextNorm.reload_exact hn lay.high space wide out pass next
    have tr : Trace W NextNorm.reloadWrites NextNorm.reload w x 3 := ⟨go,fr,pre⟩
    have off : ¬0 < w 55 := by rw [next.flag]; omega
    have small : bits (w 55) ≤ (W.env 0).width := by rw [next.flag]; exact Nat.zero_le _
    have work := (tr.mono (show NextNorm.reloadWrites ⊆ armWrites from Finset.subset_union_left))
      |>.ifNonpos (r := r[55]) (a := .atom (.const r[219] 0)) off space small
        (by simp [mem_arm, show ctl = 256 from rfl])
    refine ⟨x.update ctl 1, ?_, fun stop => by rw [stop] at e; contradiction,
      fun _ => ⟨next.flag, ⟨x, tr, rfl⟩, ?_, ?_⟩⟩
    · rw [armFuel, e]; exact work
    · intro g' edge
      have eq : g'.variance = g.variance := Option.some.inj (edge.variance.symm.trans next.edge.variance)
      rw [eq, edge.start, ← next.edge.start]
      exact after_control lay.high input
    · have h := fr 219 (by decide)
      simp [Finsupp.update_apply, show ctl = 256 from rfl, h, saved.more]

structure Round (W : Window) (a d j : ℕ) (sq : Fin n → ℚ) (s : ℚ) (C : Cache n)
    (b : ℕ) (f : Frame n) (p : Fraction) (u z : Memory) : Prop where
  path : Trace W (writes (top d j) 1) body u z (bodyFuel sq C f p)
  stages : ∃ v w, Written W a d j sq s C b f p u v w ∧ Arm W a C f w z
  row : WordsAt z (top d j) (record f p)
  cursor : z 217 = (top d (j+1) : ℤ)
  count : z 218 = ((j+1 : ℕ) : ℤ)
  terminal : f.result.variance = none →
    Quiet body u (bodyFuel sq C f p) ∧ z 219 = 0 ∧ z 56 = u 56 ∧ z 57 = u 57
  next : ∀ g, Spine.Follows f g → Ready a d (j+1) C g (pack g.variance) (z.update ctl 1)

theorem round_trace (rep : GramRebase.Represents X y D A t)
    (full : LinearIndependent ℚ A.col) (lay : Layout a d n)
    (fam : Family (gsLengthSq A) s (cache D X y) b)
    (legal : Admissible (gsLengthSq A) s (cache D X y) b f p)
    (hj : j ≤ n) (rd : Ready a d j (cache D X y) f p u) :
    let C := cache D X y
    ∃ z, Round (window a d n (entryBits C b)) a d j (gsLengthSq A) s C b f p u z := by
  intro C
  obtain ⟨v, w, h⟩ := write_record rep full lay fam legal hj rd
  obtain ⟨z, arm⟩ := arm_trace lay hj fam h
  have lo := lay.cursor j
  have path := (h.selected.path.mono (call_sub (top d j) 1)).seq
    ((h.savePath.mono (save_sub _)).seq (arm.path.mono (arm_sub ..)))
  have ptr := (arm.path.frame 217 (by rw [mem_arm]; omega)).trans h.cursor
  have count := (arm.path.frame 218 (by rw [mem_arm]; omega)).trans h.count
  refine ⟨z, path, ⟨v,w,h,arm⟩, wordsAt_frame h.row arm.path.frame ?_, ptr, count,
    fun stop => ?_, fun g edge => ?_⟩
  · simp only [Finset.disjoint_left, mem_arm, mem_rg]
    intros; omega
  · obtain ⟨early, num, den⟩ := h.selected.terminal stop
    obtain ⟨late, off⟩ := arm.closed stop
    exact ⟨early.seq h.selected.path.steps (h.quiet.seq h.savePath.steps late), off,
      (arm.path.frame _ (by rw [mem_arm]; omega)).trans
        ((h.savePath.frame _ (by rw [mem_save]; omega)).trans num),
      (arm.path.frame _ (by rw [mem_arm]; omega)).trans
        ((h.savePath.frame _ (by rw [mem_save]; omega)).trans den)⟩
  · have reload := arm.openCut (by rw [edge.variance]; simp)
    refine ⟨after_control lay.high (reload.next g edge), ?_, ?_, ?_⟩
    all_goals simp [Finsupp.update_apply, show ctl = 256 from rfl, ptr, count, reload.running]

#print axioms bodyFuel
#print axioms roundFuel
#print axioms write_record
#print axioms arm_trace
#print axioms round_trace

end CVPRelease.SpineRAM
