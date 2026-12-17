import ExactCVP.ReleaseOrderFrameFixture

/-! # Linked tests at the minimum stack base -/

namespace CVPRelease.OrderFrame

open LinftySVP.Algorithm (Memory Program State run run_add bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment fragment_length SameOutside Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

open ScoreFold (StreamAt Reply)

namespace Boundary

variable {s t : State} {H : Program} {x y : Bool}

def testReply (p : ℕ) (hit : Bool) : Reply 1 := if hit then some (p, neg) else none

def scoreWindow := ScoreRAM.window 284 3 1 1

/-- The same 164-tick path tests all four flag patterns. -/
structure Tested (H : Program) (x y : Bool) (s t : State) : Prop where
  run_eq : run H 164 s = PMF.pure t
  next : t.pc = s.pc+164
  live : t.halted = false
  bank : ∀ i, Caller i → t.mem i = s.mem i
  entry : t.mem 129 = 265
  quota : t.mem 212 = s.mem 212
  link : t.mem 257 = 265
  addressReg : t.mem 222 = 265
  cursor : t.mem 225 = 284
  clean : Guest.Clean 284 t.mem
  first : t.mem 265 = tag x ∧ t.mem 266 = address x 282
  second : t.mem 267 = tag y ∧ t.mem 268 = address y 283
  descriptors : StreamAt scoreWindow 3 t.mem 265 [testReply 282 x, testReply 283 y]
  mid : ∃ a b c d, Journey H 265 283 284 3 3 11 11 s a b c d t (answer x) (answer y) ∧
    Clobbered 282 x b.mem ∧ Clobbered 283 y d.mem ∧ c.mem 129 = 283 ∧
    c.mem 212 = s.mem 212 ∧ c.mem 257 = 265

theorem attached {p : ℕ} {m : Memory} (h : Clobbered p x m) :
    reply m (answer x) = testReply p x := by
  cases x <;> simp [reply, answer, testReply, h.pointer, address]

theorem exercise (entry : Entry 265 s.mem) (live : s.halted = false)
    (site : Guest.Placed H s.pc (code x y)) : ∃ t, Tested H x y s t := by
  unfold code at site
  obtain ⟨a, start, ready, step⟩ := compose entry live (Compile.placed_left site)
  have site₁ := Compile.placed_right site
  rw [OrderFrame.lengths.1, ← show a.pc = s.pc+44 from start.next] at site₁
  obtain ⟨b, run₁, pc₁, live₁, bad₁, first, sep₁⟩ :=
    test_placed (p := 282) le_rfl (by decide) ready.clean start.path.live
      (Compile.placed_left site₁)
  have site₂ := Compile.placed_right site₁
  rw [(lengths x y).1, ← pc₁] at site₂
  have seen₁ : b ∈ (run H 11 a).support := by rw [run₁, PMF.mem_support_pure_iff]
  obtain ⟨c, between, _, reload, step'⟩ := step seen₁ first live₁ (Compile.placed_left site₂)
  have site₃ := Compile.placed_right site₂
  rw [OrderFrame.lengths.2.1, ← show c.pc = b.pc+49 from between.next] at site₃
  obtain ⟨d, run₂, pc₂, live₂, bad₂, second, sep₂⟩ :=
    test_placed (p := 283) (by decide) le_rfl reload.clean between.path.live
      (Compile.placed_left site₃)
  have site₄ := Compile.placed_right site₃
  rw [(lengths x y).2.1, ← pc₂] at site₄
  have seen₂ : d ∈ (run H 11 c).support := by rw [run₂, PMF.mem_support_pure_iff]
  obtain ⟨t, j, _, _, result⟩ := step' seen₂ second live₂ site₄
  have out := result (Compatible.of_separate sep₁ sep₂)
  have stream : StreamAt scoreWindow 3 t.mem 265 [reply b.mem (answer x), reply d.mem (answer y)] :=
    out.stream le_rfl le_rfl
  rw [attached bad₁, attached bad₂] at stream
  refine ⟨t, j.pure run₁ run₂, ?_, j.finish.path.live, out.bank, out.restored.2.2.1,
    out.restored.2.1, out.link, out.addr, out.cursor, out.clean,
    ⟨out.left.tag.trans bad₁.flag, out.left.ptr.trans bad₁.pointer⟩,
    ⟨out.right.tag.trans bad₂.flag, out.right.ptr.trans bad₂.pointer⟩,
    stream, a, b, c, d, j, bad₁, bad₂, reload.ptr, reload.quota, reload.link⟩
  rw [j.finish.next, pc₂, between.next, pc₁, start.next]
  rfl

theorem both_absent (entry : Entry 265 s.mem) (live : s.halted = false)
    (site : Guest.Placed H s.pc (code false false)) :
    ∃ t, Tested H false false s t ∧ t.mem 265 = 0 ∧ t.mem 266 = 0 ∧
      t.mem 267 = 0 ∧ t.mem 268 = 0 ∧
      StreamAt scoreWindow 3 t.mem 265 ([none,none] : List (Reply 1)) := by
  obtain ⟨t, h⟩ := exercise entry live site
  exact ⟨t, h, h.first.1, h.first.2, h.second.1, h.second.2, h.descriptors⟩

theorem only_first (entry : Entry 265 s.mem) (live : s.halted = false)
    (site : Guest.Placed H s.pc (code true false)) :
    ∃ t, Tested H true false s t ∧ t.mem 266 = 282 ∧ t.mem 282 = -7 ∧
      StreamAt scoreWindow 3 t.mem 265 [some (282,neg),none] := by
  obtain ⟨t, h⟩ := exercise entry live site
  have row := (h.descriptors.head.payload (282,neg) rfl).2.1.data
  exact ⟨t, h, h.first.2, row 0, h.descriptors⟩

theorem only_second (entry : Entry 265 s.mem) (live : s.halted = false)
    (site : Guest.Placed H s.pc (code false true)) :
    ∃ t, Tested H false true s t ∧ t.mem 268 = 283 ∧ t.mem 283 = -7 ∧
      StreamAt scoreWindow 3 t.mem 265 [none,some (283,neg)] := by
  obtain ⟨t, h⟩ := exercise entry live site
  have row := (h.descriptors.tail.head.payload (283,neg) rfl).2.1.data
  exact ⟨t, h, h.second.2, row 0, h.descriptors⟩

theorem both_present (entry : Entry 265 s.mem) (live : s.halted = false)
    (site : Guest.Placed H s.pc (code true true)) :
    ∃ t, Tested H true true s t ∧ t.mem 266 = 282 ∧ t.mem 268 = 283 ∧
      StreamAt scoreWindow 3 t.mem 265 [some (282,neg),some (283,neg)] := by
  obtain ⟨t, h⟩ := exercise entry live site
  exact ⟨t, h, h.first.2, h.second.2, h.descriptors⟩

theorem linked (before after : Program) (x y : Bool) (pc : s.pc = before.length)
    (entry : Entry 265 s.mem) (live : s.halted = false) :
    let H := before ++ code x y ++ after
    ∃ t, Tested H x y s t ∧ H[t.pc]? = after[0]? ∧
      ∀ k, run H (164+k) s = run H k t := by
  intro H
  have site : Guest.Placed H s.pc (code x y) := by
    rw [pc]
    exact Dock.placed_between before _ after
  obtain ⟨t, h⟩ := exercise entry live site
  refine ⟨t, h, ?_, fun k => ?_⟩
  · rw [h.next, pc, ← (lengths x y).2.2, ← List.length_append]
    unfold H
    rw [List.getElem?_append_right le_rfl, Nat.sub_self]
  · rw [run_add, h.run_eq, PMF.pure_bind]

#print axioms attached
#print axioms exercise
#print axioms both_absent
#print axioms only_first
#print axioms only_second
#print axioms both_present
#print axioms linked

end Boundary

end CVPRelease.OrderFrame
