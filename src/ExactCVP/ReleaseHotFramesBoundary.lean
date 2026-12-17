import ExactCVP.ReleaseHotFramesProbe
import ExactCVP.ReleaseHotFramesWidth

/-! # Nonzero placement, signed links, dirty guests and exact capacity -/
namespace CVPRelease.HotFrames

open LinftySVP.Algorithm (Program State Memory run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open TurnStack
open Spill (Reg Checked)
open Spec (Coeff)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)
open scoped RSA.Machine.Primitives

namespace Boundary

def price (H : ℕ) (full : Bool) := cost H 9 (dirty ++ reply full).length

variable {P : Program} {a s : State} {D H k l : ℕ}

theorem probe_placed (full : Bool) (entry : Entry D a.mem)
    (link : a.mem 257 = ((D-l : ℕ) : ℤ)) (room : D + (list full).length + k ≤ H)
    (live : a.halted = false) (here : Guest.Placed P a.pc (probe full a.pc)) :
    ∃ t, Paid P (dirty ++ reply full) H 9 (dirtySet ∪ replySet D) a t ∧
      Return (probe full) a D H k (list full) t ∧ t.mem 212 = -7 ∧ t.mem 225 = -7 ∧
      t.mem 158 = -7 ∧ t.mem 241 = -7 := by
  have lo := entry.high
  obtain ⟨u, trash, restored, val, stale, shift, dim⟩ :=
    dirty_checked (H := H) lo (by omega) link
  have old (i : ℕ) (hi : 265 ≤ i) : u i = a.mem i := by
    apply trash.frame
    simp [dirtySet]
    omega
  have st : Entry D u := ⟨lo, (trash.frame _ (by decide)).trans entry.cursor,
    fun i hi => (old i (by omega)).trans (entry.clean _ hi)⟩
  obtain ⟨v, result, safe, arr, bad⟩ := reply_checked full st val room
  have both : Checked (win H 9) (dirty ++ reply full) a.mem v (dirtySet ∪ replySet D) :=
    (trash.enlarge Finset.subset_union_left).append (result.enlarge Finset.subset_union_right)
  obtain ⟨t, paid, mem⟩ := placed both live here
  have ret : Return (probe full) a D H k (list full) t := by
    refine ⟨paid.live, ?_, ?_, mem.symm ▸ arr⟩
    · rw [paid.next, probe, TurnStack.length]
    · rw [mem]
      exact ⟨safe.anchor.trans restored, fun i low lt => (safe.prior i low lt).trans (old i low)⟩
  refine ⟨t, paid, ret, ?_⟩
  rw [mem]
  exact ⟨bad, (result.frame _ (by simp [replySet]; omega)).trans stale,
    (result.frame _ (by simp [replySet]; omega)).trans shift,
    (result.frame _ (by simp [replySet]; omega)).trans dim⟩

theorem probe_stage (full : Bool) (entry : Entry D a.mem)
    (link : a.mem 257 = ((D-l : ℕ) : ℤ)) (room : D + (list full).length + k ≤ H)
    (live : a.halted = false) (here : Guest.Placed P a.pc (probe full a.pc)) :
    ∃ μ, Stage P a (price H full) (PMF.pure (list full)) (Return (probe full) a D H k) μ ∧
      ∀ z ∈ μ.support, z.state.mem 212 = -7 ∧ z.state.mem 225 = -7 ∧
        z.state.mem 158 = -7 ∧ z.state.mem 241 = -7 := by
  obtain ⟨t, paid, ret, junk⟩ := probe_placed full entry link room live here
  refine ⟨_, ⟨paid.segment (list full), PMF.pure_map .., ?_⟩, ?_⟩
  · intro z hz
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
    exact ⟨ret, paid.time⟩
  · intro z hz
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
    exact junk

/-- The left reply occupies exactly one word and the right reply none.
The right frame starts at F+19 and its clean frontier is exactly H. -/
theorem exact_fit {m F q : ℕ} {tag : Coeff 1}
    (input : Input m F q tag s.mem) (live : s.halted = false)
    (here : Guest.Placed P s.pc (program (probe true) (probe false) s.pc)) :
    let T := F+27
    ∃ ρ, Execution (probe true) (probe false) P s m F T q
      (max (savedWidth s.mem) (addressBits T)) (price T true) (price T false) tag
      (PMF.pure (list true)) (PMF.pure []) ρ ∧
      ∀ e ∈ ρ.support, e.value = (list true, []) ∧ e.state.mem 257 = s.mem 257 ∧
        e.state.mem 158 = (q : ℤ) ∧ e.state.mem 241 = (m : ℤ) ∧
        e.state.mem 159 = ((F+18 : ℕ) : ℤ) ∧ e.state.mem (F+18) = -7 ∧
        e.state.mem 218 = ((F+27 : ℕ) : ℤ) ∧ e.state.mem 212 = ((F+27 : ℕ) : ℤ) ∧
        e.state.mem 248 = ((F+27 : ℕ) : ℤ) ∧ e.state.pc = s.pc + 218 := by
  let W := max (savedWidth s.mem) (addressBits (F+27))
  have first : LeftSlot (probe true) P s m F (F+27) q W (price (F+27) true) tag
      (PMF.pure (list true)) := by
    intro a _ live _ start site
    obtain ⟨μ, h, _⟩ := probe_stage true (D := F+18) (l := 18) (k := 8) (H := F+27)
      start.entry (by rw [Nat.add_sub_cancel]; exact start.anchor)
      (by simp [list]) live site
    exact ⟨μ, h⟩
  have second : RightSlot (probe true) (probe false) P s m F (F+27) q W (price (F+27) true)
      (price (F+27) false) tag (PMF.pure (list true)) (PMF.pure []) := by
    intro a μ ν _ x _ ret b _ live _ push start site
    obtain ⟨φ, h, _⟩ := probe_stage false (D := free x.state.mem+8) (l := 8) (k := 0)
      (H := F+27) push.entry (by rw [Nat.add_sub_cancel]; exact start.anchor)
      (by simpa [list] using ret.back.array.bound) live site
    exact ⟨φ, h⟩
  obtain ⟨ρ, path⟩ := execute input (by decide) (by omega) (input.fits (by omega)
    (saved_fits s.mem)) (le_max_right ..) live here first second
  refine ⟨ρ, path, ?_⟩
  intro e he
  have value : e.value = (list true, []) := by
    have hit : e.value ∈ (ρ.map Exit.value).support := (PMF.mem_support_map_iff ..).mpr ⟨e, he, rfl⟩
    rw [path.stage.law, ordered, PMF.pure_bind, PMF.pure_map, PMF.mem_support_pure_iff] at hit
    exact hit
  have done := (path.stage.post e he).1
  obtain ⟨G, out⟩ := done.result
  rw [value] at out
  obtain ⟨_, lo, room, high, cap, endp, _⟩ := out.order
  simp only [list, ite_true, List.length_cons, List.length_nil, Nat.mul_one] at room cap
  have xeq : leftBase e.state.mem = F+18 := by omega
  have yeq : base e.state.mem = F+27 := by omega
  have feq : free e.state.mem = F+27 := by omega
  have word := out.first.data ⟨0, by decide⟩ (0 : Fin 1)
  rw [xeq] at word
  refine ⟨value, out.anchor, out.stock.shift, out.stock.rows, ?_, word, ?_,
    out.cursor.trans (out.second.frontier.trans (congrArg Nat.cast feq)),
    out.second.frontier.trans (congrArg Nat.cast feq), ?_⟩
  · rw [out.first.pointer, xeq]
  · rw [out.second.pointer, yeq]
  · have hl : ∀ pc, (probe true pc).length = 17 := fun _ => TurnStack.length _
    have hr : ∀ pc, (probe false pc).length = 16 := fun _ => TurnStack.length _
    rw [done.pc, exitPC, hl, hr]

end Boundary

#print axioms saved_fits
#print axioms Boundary.dirty
#print axioms Boundary.reply
#print axioms Boundary.probe
#print axioms Boundary.dirty_checked
#print axioms Boundary.reply_checked
#print axioms Boundary.probe_stage
#print axioms Boundary.exact_fit

end CVPRelease.HotFrames
