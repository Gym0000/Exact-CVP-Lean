import ExactCVP.ReleaseSpillMain
import ExactCVP.ReleaseSpillCost

/-!
# Boundary executions

A zero-length image returns without fetching. A second example spills the
highest and lowest registers in that order, at the lowest permitted base.
Four actual instructions overwrite both sources, destroy the old pointer,
and place the new pointer in the former temporary.
-/

namespace CVPRelease.Spill

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

namespace Boundary

variable {H : Program} {s a t : State} {p : ℕ} {h : Reg}

theorem empty (d : Direction) (high : 258 ≤ p) (ptr : s.mem h.val = (p : ℤ))
    (live : s.halted = false) :
    image d h [] = [] ∧ Return H d h p [] 0 s s ∧ bill d h [] s.mem = 0 := by
  have ok : Valid h [] := by simp [Valid]
  have wide : Fits d p [] s.mem 0 := fun _ hi => False.elim (Nat.not_lt_zero _ hi)
  have site : Guest.Placed H s.pc (image d h []) := fun _ hi =>
    False.elim (Nat.not_lt_zero _ hi)
  obtain ⟨t, q⟩ := placed ok high ptr wide live site
  have eq : t = s := (PMF.mem_support_pure_iff _ _).mp (by
    change t ∈ (run H (3* ([] : List Reg).length) s).support
    rw [q.run_eq, PMF.mem_support_pure_iff])
  subst t
  exact ⟨rfl, q, rfl⟩

def pair : List Reg := [⟨255, by decide⟩, ⟨0, by decide⟩]
def alt : Reg := ⟨20, by decide⟩

theorem legal : Valid mainPtr pair ∧ Valid alt pair ∧
    (scratch mainPtr).val = 20 ∧ (scratch alt).val = 21 := by
  simp [Valid, pair, mainPtr, alt, scratch]

theorem reject : ¬Valid mainPtr [255, 255] ∧ ¬Valid mainPtr [104] ∧
    ¬Valid mainPtr [20] ∧ ¬Valid mainPtr [21] ∧ ¬Valid mainPtr [22] := by
  simp [Valid, mainPtr]

def middleOps : Ops :=
  [.const ⟨255, by decide⟩ (-1), .const ⟨0, by decide⟩ (-2),
   .const mainPtr (-9), .const alt 258]

def middleCode : Program := fragment ctl (lowered (block middleOps)) 0

def code : Program := saveCode pair mainPtr ++ (middleCode ++ restoreCode pair alt)

theorem lengths : (saveCode pair mainPtr).length = 6 ∧ middleCode.length = 4 ∧
    (restoreCode pair alt).length = 6 ∧ code.length = 16 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem middle (live : a.halted = false) (pl : Guest.Placed H a.pc middleCode) :
    ∃ b, run H 4 a = PMF.pure b ∧ b.pc = a.pc+4 ∧ b.halted = false ∧
      b.mem 255 = -1 ∧ b.mem 0 = -2 ∧ b.mem 104 = -9 ∧ b.mem 20 = 258 ∧
      SameOutside {255, 0, 104, 20} a.mem b.mem := by
  have loc : At H a.pc (fragment ctl (lowered (block middleOps)) a.pc) := by
    rw [WalkAdvance.block_fixed middleOps a.pc 0]
    exact pl
  have safe : safeBlock (window 258 0 9) middleOps a.mem := by
    simp [middleOps, safeBlock, safeOp, Named.Op.lower, Op.instruction,
      memoryAddresses, operands]
    decide
  have wr : writesIn {255, 0, 104, 20} middleOps a.mem := by
    simp [middleOps, writesIn, Named.Op.lower, Op.writeAddress, mainPtr, alt]
  obtain ⟨b, mem, pc, running, spans⟩ := Steps.block middleOps safe a rfl
  refine ⟨b, (spans H live loc _ le_rfl).run, pc, running live, ?_, ?_, ?_, ?_,
    mem.symm ▸ evalBlock_frame wr⟩ <;>
    simp [mem, middleOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      mainPtr, alt]

/-- All unmentioned words, including both scratch values, both old cells
and the adjacent sentinels, are arbitrary signed integers. -/
theorem clobber (live : s.halted = false) (ptr : s.mem 104 = 258)
    (site : Guest.Placed H s.pc code) :
    ∃ a b t, Sandwich H mainPtr alt 258 pair (width .save 258 pair s.mem) 4 s a b t ∧
      b.mem 255 = -1 ∧ b.mem 0 = -2 ∧ run H 16 s = PMF.pure t ∧
      t.pc = s.pc + 16 ∧ t.halted = false ∧
      t.mem 255 = s.mem 255 ∧ t.mem 0 = s.mem 0 ∧
      t.mem 258 = s.mem 255 ∧ t.mem 259 = s.mem 0 ∧
      t.mem 104 = -9 ∧ t.mem 20 = 258 ∧
      t.mem 257 = s.mem 257 ∧ t.mem 260 = s.mem 260 := by
  unfold code at site
  obtain ⟨a, q⟩ := save_placed (p := 258) legal.1 le_rfl ptr live (Compile.placed_left site)
  have tail := Compile.placed_right site
  rw [lengths.1, ← show a.pc = s.pc+6 from q.next] at tail
  obtain ⟨b, mid, pc, running, hi, lo, gone, base, fr⟩ :=
    middle q.live (Compile.placed_left tail)
  have last := Compile.placed_right tail
  rw [lengths.2.1, ← pc] at last
  have kept : Kept 258 pair.length a.mem b.mem := by
    intro i _
    apply fr
    simp
    omega
  obtain ⟨t, x, path, restored, next, out⟩ :=
    sandwich_pure (g := alt) q legal.2.1 mid kept base running last
  have same := x.frame fr
  refine ⟨a, b, t, x, hi, lo, path, ?_, out,
    restored ⟨255, by decide⟩ (by decide), restored ⟨0, by decide⟩ (by decide),
    x.cell 0 (by decide), x.cell 1 (by decide),
    (x.restore.frame 104 (by decide)).trans gone, x.restore.pointer,
    same 257 (by decide), same 260 (by decide)⟩
  rw [next, pc, q.next]
  rfl

/-- A linked caller may place even a destructive continuation immediately
after the last load. It has not yet executed at the 16-step return. -/
theorem linked (before after : Program) (pc : s.pc = before.length)
    (live : s.halted = false) (ptr : s.mem 104 = 258) :
    let H := before ++ code ++ after
    ∃ t, run H 16 s = PMF.pure t ∧ H[t.pc]? = after[0]? ∧
      t.mem 255 = s.mem 255 ∧ t.mem 0 = s.mem 0 ∧ t.mem 104 = -9 ∧
      ∀ k, run H (16+k) s = run H k t := by
  intro H
  have pl : Guest.Placed H s.pc code := by rw [pc]; exact Dock.placed_between before code after
  obtain ⟨_, _, t, _, _, _, path, next, _, hi, lo, _, _, gone, _⟩ := clobber live ptr pl
  refine ⟨t, path, ?_, hi, lo, gone, fun k => ?_⟩
  · rw [next, pc, ← lengths.2.2.2, ← List.length_append]
    unfold H
    rw [List.getElem?_append_right le_rfl, Nat.sub_self]
  · rw [run_add, path, PMF.pure_bind]

#print axioms code
#print axioms empty
#print axioms reject
#print axioms middle
#print axioms clobber
#print axioms linked

end Boundary
end CVPRelease.Spill
