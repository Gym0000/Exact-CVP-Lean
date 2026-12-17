import ExactCVP.ReleaseSpineRAMLayout

/-! # Selection and the six words available before the guarded reload -/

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

def callFuel (sq : Fin n → ℚ) (C : Cache n) (f : Frame n) (p : Fraction) :=
  NextNorm.fuel C f.start p (f.data sq) f.variance

def selectFuel (sq : Fin n → ℚ) (C : Cache n) (f : Frame n) (p : Fraction) :=
  if n = 0 then 6 else 1 + callFuel sq C f p

theorem Admissible.duration (h : Admissible sq s C b f p) :
    selectFuel sq C f p ≤ 6 + NextNorm.stepBudget n (entryBits C b) := by
  unfold selectFuel
  split
  · omega
  · rename_i nz
    have t : callFuel sq C f p ≤ NextNorm.stepBudget n (entryBits C b) :=
      (h.paid (Nat.pos_of_ne_zero nz)).duration
    omega

theorem Family.context (fam : Family sq s C b) (mem : f ∈ plan sq s n) :
    Spine.Context sq n f :=
  (Spine.plan_trace le_rfl fam.nonneg fam.pos).context f mem

theorem Family.pass (fam : Family sq s C b) (hn : 0 < n) (mem : f ∈ plan sq s n)
    (out : NextNorm.Output a f.start C p (f.data sq) f.variance u v) :
    Handoff sq s C b f u v :=
  NextNorm.handoff hn fam.nonneg fam.pos fam.lengths fam.seed mem out

theorem quiet_call (hn : 0 < n) (high : 257 ≤ a) (legal : Admissible sq s C b f p)
    (x : Input a f.start C p u) (stop : f.result.variance = none) :
    Quiet NextNorm.text u (callFuel sq C f p) := by
  intro P e he live code r hr
  have input : Input a f.start C p e.mem := he.symm ▸ x
  obtain ⟨z, pass, placed⟩ := (legal.paid hn).call a high e input live
  have done := pass.output.stop.mpr (pass.ctx.terminal.mp stop)
  have exec := (placed P code _ le_rfl).1
  have off := (exec.stopped (exec.output.words.2.1.mp done)).2.2.2.2
  rcases hr with rfl | rfl
  · exact off.1
  · exact off.2

theorem empty_trace (room : 256 < W.hi) (u : Memory) :
    ∃ v, Trace W NextNorm.writes empty u v 3 ∧ Quiet empty u 3 ∧
      v 50 = 0 ∧ v 51 = 0 ∧ v 55 = 1 ∧ v 56 = u 56 ∧ v 57 = u 57 := by
  have a := Build.const_run (E := NextNorm.writes) (m := u) r[50] 0 room
    (by simp [NextNorm.mem_writes]) (Nat.zero_le _)
  have b := Build.const_run (E := NextNorm.writes) (m := u.update 50 0) r[51] 0 room
    (by simp [NextNorm.mem_writes]) (Nat.zero_le _)
  have c := Build.const_run (E := NextNorm.writes) (m := (u.update 50 0).update 51 0)
    r[55] 1 room (by simp [NextNorm.mem_writes]) (WarmTargets.one_width W)
  refine ⟨_, a.seq (b.seq c), Quiet.seq (Quiet.atom _ ?_) a.steps
    (Quiet.seq (Quiet.atom _ ?_) b.steps (Quiet.atom (.const r[55] 1) ?_)), ?_⟩
  · intro q hq; simp [Named.Op.lower, instruction, memoryAddresses]; omega
  · intro q hq; simp [Named.Op.lower, instruction, memoryAddresses]; omega
  · intro q hq; simp [Named.Op.lower, instruction, memoryAddresses]; omega
  · simp [Finsupp.update_apply]

/-- At positive rank the selected memory is exactly the subroutine's
return memory. The zero-rank bypass has the same descriptor contract. -/
structure Selected (W : Window) (a : ℕ) (sq : Fin n → ℚ) (s : ℚ) (C : Cache n)
    (b : ℕ) (f : Frame n) (p : Fraction) (u v : Memory) : Prop where
  path : Trace W NextNorm.writes select u v (selectFuel sq C f p)
  input : Input a f.start C p v
  words : snapshot v = record f p
  flag : v 55 = if f.result.variance.isSome then 0 else 1
  small : ∀ r ∈ sources, bits (v r.val) ≤ (W.env 0).width
  terminal : f.result.variance = none →
    Quiet select u (selectFuel sq C f p) ∧ v 56 = u 56 ∧ v 57 = u 57
  invoke : 0 < n →
    Trace W NextNorm.writes NextNorm.text u v (callFuel sq C f p) ∧
    NextNorm.Output a f.start C p (f.data sq) f.variance u v ∧ Handoff sq s C b f u v

theorem select_result (legal : Admissible sq s C b f p)
    (ctx : Spine.Context sq n f) (nr : n ≤ W.hi) (wide : entryBits C b ≤ (W.env 0).width)
    (x : Input a f.start C p v) (idx : v 50 = (f.result.index : ℤ))
    (lo : v 51 = (f.cut : ℤ)) (flag : v 55 = if f.result.variance.isSome then 0 else 1)
    (idxSize : bits (v 50) ≤ (W.env 0).width) :
    snapshot v = record f p ∧ ∀ r ∈ sources, bits (v r.val) ≤ (W.env 0).width := by
  have raw := legal.width.trans wide
  simp only [inputBits, max_le_iff] at raw
  have hx : bits (v 211) ≤ (W.env 0).width := by
    rw [x.offset]; exact address_word (ctx.bounded.trans nr)
  have lc : bits (v 51) ≤ (W.env 0).width := by
    rw [lo]; exact address_word (f.cut_le.trans (ctx.budget.trans nr))
  have bit : bits (v 55) ≤ (W.env 0).width := by
    rw [flag]; split
    · exact Nat.zero_le _
    · exact WarmTargets.one_width W
  refine ⟨by rw [snapshot, x.offset, x.num, x.den, idx, lo, flag, record], ?_⟩
  simp only [sources, List.mem_cons, List.not_mem_nil, or_false]
  rintro r (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact hx
  · exact x.num.symm ▸ raw.2.2.1
  · exact x.den.symm ▸ raw.2.2.2
  · exact idxSize
  · exact lc
  · exact bit

theorem rank_room (a d n F : ℕ) : n+1 ≤ (window a d n F).hi := by
  have := dest_room a d n F
  unfold top at this
  omega

theorem select_zero {sq : Fin 0 → ℚ} {C : Cache 0} {f : Frame 0}
    (high : 257 ≤ a) (fam : Family sq s C b) (legal : Admissible sq s C b f p)
    (input : Input a f.start C p u) :
    ∃ v, Selected (window a d 0 (entryBits C b)) a sq s C b f p u v := by
  let W := window a d 0 (entryBits C b)
  have ctx := fam.context legal.member
  have eq : f = Spine.call sq 0 f.variance 0 := by
    have zero := Nat.eq_zero_of_le_zero ctx.bounded
    exact ctx.eq_call.trans (by rw [zero])
  have idx : f.result.index = 0 := (congrArg (fun z => z.result.index) eq).trans (empty_index ..)
  have cut : f.cut = 0 := (congrArg Frame.cut eq).trans (Spine.plan_empty sq _ 0).2.1
  have stop := ctx.terminal.mpr (Nat.eq_zero_of_le_zero (f.finish_le ctx.bounded))
  have off : ¬0 < u 205 := by simp [input.rank]
  have size : bits (u 205) ≤ (W.env 0).width := by rw [input.rank]; exact Nat.zero_le _
  obtain ⟨z, tr, safe, ix, lo, bit, num, den⟩ := empty_trace (W := W) (room ..) u
  have path := tr.ifNonpos (r := r[205]) (a := NextNorm.text) off (room ..) size
    (by simp [NextNorm.mem_writes, show ctl = 256 from rfl])
  let v := z.update ctl 1
  have x : Input a f.start C p v := input.frame high path.frame
  have index : v 50 = (f.result.index : ℤ) := by
    simp [v, Finsupp.update_apply, show ctl = 256 from rfl, ix, idx]
  have lower : v 51 = (f.cut : ℤ) := by
    simp [v, Finsupp.update_apply, show ctl = 256 from rfl, lo, cut]
  have flag : v 55 = if f.result.variance.isSome then 0 else 1 := by
    simp [v, Finsupp.update_apply, show ctl = 256 from rfl, bit, stop]
  obtain ⟨row, small⟩ := select_result legal ctx (Nat.zero_le _) (word_room a d 0 _)
    x index lower flag (by rw [index, idx]; exact Nat.zero_le _)
  refine ⟨v, path, x, row, flag, small, fun _ => ⟨?_, ?_⟩, fun h => (Nat.lt_irrefl _ h).elim⟩
  · exact Quiet.ifNonpos (r := r[205]) (x := NextNorm.text) off (by decide) tr.steps safe
  · simp [v, show ctl = 256 from rfl, Finsupp.update_apply, num, den]

theorem select_trace (rep : GramRebase.Represents X y D A t)
    (full : LinearIndependent ℚ A.col) (high : 257 ≤ a)
    (fam : Family (gsLengthSq A) s (cache D X y) b)
    (legal : Admissible (gsLengthSq A) s (cache D X y) b f p)
    (x : Input a f.start (cache D X y) p u) :
    let C := cache D X y
    ∃ v, Selected (window a d n (entryBits C b)) a (gsLengthSq A) s C b f p u v := by
  by_cases nz : n = 0
  · subst n; exact select_zero high fam legal x
  intro C
  have hn := Nat.pos_of_ne_zero nz
  let W := window a d n (entryBits C b)
  have ctx := fam.context legal.member
  have nr : n ≤ W.hi := (Nat.le_succ n).trans (rank_room ..)
  have test : 0 < u 205 := by rw [x.rank]; exact Int.natCast_pos.mpr hn
  have testBits : bits (u 205) ≤ (W.env 0).width := by rw [x.rank]; exact address_word nr
  obtain ⟨v, step, out, fr, pre⟩ := NextNorm.exact_run (call_room (d := d) ctx.bounded legal.width)
    rep full hn high ctx.bounded ctx.positive legal.value x
  have tr : Trace W NextNorm.writes NextNorm.text u v (callFuel (gsLengthSq A) C f p) :=
    ⟨step, fr, pre⟩
  have pass := fam.pass hn legal.member out
  have flag : v 55 = if f.result.variance.isSome then 0 else 1 := by
    cases eq : f.result.variance with
    | none => exact pass.output.stop.mpr (ctx.terminal.mp eq)
    | some q => exact (pass.output.proper q eq).1
  have idxSize : bits (v 50) ≤ (W.env 0).width :=
    (out.record_bits hn 50 (by decide) (by decide)).trans
      ((NextNorm.payload_growth hn b).trans
        (((le_max_right ..).trans (le_max_right ..)).trans (word_room a d n (entryBits C b))))
  obtain ⟨row, small⟩ := select_result legal ctx nr (word_room a d n _) out.input
    pass.output.index pass.output.lower flag idxSize
  refine ⟨v, ?_, out.input, row, flag, small, fun stop => ?_, fun _ => ⟨tr, out, pass⟩⟩
  · rw [selectFuel, ite_eq_right nz]
    exact tr.ifPos (r := r[205]) test (room ..) testBits
  · rw [selectFuel, ite_eq_right nz]
    exact ⟨Quiet.ifPos (r := r[205]) test (by decide) (quiet_call hn high legal x stop),
      pass.output.skipped (ctx.terminal.mp stop)⟩

#print axioms callFuel
#print axioms selectFuel
#print axioms select_zero
#print axioms select_trace

end CVPRelease.SpineRAM
