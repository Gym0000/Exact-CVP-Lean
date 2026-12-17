import ExactCVP.ReleasePairEndBranches
import ExactCVP.ReleasePairEndRead

/-! # The selected payload in the memory after restoring the link -/
namespace CVPRelease.PairEnd

open LinftySVP.Algorithm (State Program run)
open OrientFork (Request Packet Replies read)
open CVPRelease.Flow (Exit)
open CVP.Parameters (hot)
open Spec (Coeff)
open CVPBase.Distance (squared)

variable {m n : ℕ} {r : Request m n} {P Z : Program} {s : State}
    {K : ℕ} {v : Exit (Replies n)} {z : Exit (Coeff n)} {p : Packet n}

namespace Selection

variable (h : Selection r P Z K s v z p)
include h

/-- Both descriptors and all present rows remain readable on return. -/
theorem descriptors :
    z.state.mem p.desc = ScoreFold.flag p.first ∧
    z.state.mem (p.desc+2) = ScoreFold.flag p.second ∧
    (∀ x, p.first = some x → z.state.mem (p.desc+1) = (x.1 : ℤ) ∧
      Edge.RowAt z.state.mem x.1 x.2) ∧
    (∀ y, p.second = some y → z.state.mem (p.desc+3) = (y.1 : ℤ) ∧
      Edge.RowAt z.state.mem y.1 y.2) := by
  have ds := h.stored.stream
  have hi := ds.high
  refine ⟨(h.kept _ hi).trans ds.head.tag, (h.kept _ (by omega)).trans ds.tail.head.tag, ?_, ?_⟩
  · intro x hx
    obtain ⟨ptr,loc,_⟩ := ds.head.payload x hx
    exact ⟨(h.kept _ (by omega)).trans ptr,
      fun i => (h.kept _ (loc.high.trans (Nat.le_add_right ..))).trans (loc.data i)⟩
  · intro y hy
    obtain ⟨ptr,loc,_⟩ := ds.tail.head.payload y hy
    exact ⟨(h.kept _ (by omega)).trans ptr,
      fun i => (h.kept _ (loc.high.trans (Nat.le_add_right ..))).trans (loc.data i)⟩

theorem missing (a : p.first = none) (b : p.second = none) :
    z.state.mem 216 = 0 ∧ z.state.mem 217 = (p.top : ℤ) ∧
    z.state.mem 225 = ((p.top+n : ℕ) : ℤ) ∧ z.value = 0 ∧
    Edge.RowAt z.state.mem p.top (0 : Coeff n) := by
  have flag := h.tag
  have ptr := h.ptr
  have val := h.value
  rw [Packet.selected,a,b] at flag
  rw [Packet.pointer,Packet.selected,a,b] at ptr
  rw [← h.pair,Packet.values,a,b] at val
  have addr : z.state.mem 217 = (p.top : ℤ) := ptr
  have zero : z.value = 0 := val
  have row := h.post.row
  rw [zero,addr,Int.toNat_natCast] at row
  exact ⟨flag,addr,h.cursor,zero,row⟩

theorem selected {x : ScoreFold.Row n} (winner : p.selected r = some x) :
    z.state.mem 216 = 1 ∧ z.state.mem 217 = (x.1 : ℤ) ∧
    z.value = x.2 ∧ read n z.state.mem = x.2 := by
  have flag := h.tag
  have ptr := h.ptr
  rw [winner] at flag
  rw [Packet.pointer,winner] at ptr
  have addr : z.state.mem 217 = (x.1 : ℤ) := ptr
  have data : Edge.RowAt z.state.mem x.1 x.2 := by
    obtain ⟨_,_,l,g⟩ := h.descriptors
    unfold Packet.selected at winner
    cases a : p.first with
    | none =>
      cases b : p.second with
      | none => rw [a,b] at winner; contradiction
      | some y =>
        rw [a,b,ScoreFold.advance] at winner
        cases winner
        exact (g _ b).2
    | some y =>
      cases b : p.second with
      | none =>
        rw [a,b,ScoreFold.advance] at winner
        cases winner
        exact (l _ a).2
      | some w =>
        rw [a,b,ScoreFold.advance] at winner
        split at winner
        · cases winner; exact (g _ b).2
        · cases winner; exact (l _ a).2
  have eq : read n z.state.mem = x.2 := by
    rw [OrientFork.read, addr, Int.toNat_natCast]
    exact funext data
  exact ⟨flag,addr,h.post.read_eq.symm.trans eq,eq⟩

theorem only_left {x : ScoreFold.Row n} (a : p.first = some x) (b : p.second = none) :
    z.state.mem 216 = 1 ∧ z.state.mem 217 = (x.1 : ℤ) ∧
    z.value = x.2 ∧ read n z.state.mem = x.2 :=
  h.selected (by rw [Packet.selected,a,b]; rfl)

theorem only_right {y : ScoreFold.Row n} (a : p.first = none) (b : p.second = some y) :
    z.state.mem 216 = 1 ∧ z.state.mem 217 = (y.1 : ℤ) ∧
    z.value = y.2 ∧ read n z.state.mem = y.2 :=
  h.selected (by rw [Packet.selected,a,b]; rfl)

/-- Equal distances keep the first physical occurrence even if the
two coefficients are equal but their row addresses differ. -/
theorem both {x y : ScoreFold.Row n} (a : p.first = some x) (b : p.second = some y) :
    let win := if squared r.B r.t y.2 < squared r.B r.t x.2 then y else x
    z.state.mem 216 = 1 ∧ z.state.mem 217 = (win.1 : ℤ) ∧
    z.value = win.2 ∧ read n z.state.mem = win.2 := by
  intro win
  apply h.selected (x := win)
  rw [Packet.selected, a, b, ScoreFold.advance, Tiny.score_eq, Tiny.score_eq]
  unfold win
  split <;> rfl

theorem tie {x y : ScoreFold.Row n} (a : p.first = some x) (b : p.second = some y)
    (eq : squared r.B r.t x.2 = squared r.B r.t y.2) :
    z.state.mem 217 = z.state.mem (p.desc+1) ∧ z.value = x.2 ∧ read n z.state.mem = x.2 := by
  have win := h.both a b
  simp only [eq, lt_self_iff_false, ite_false] at win
  exact ⟨win.2.1.trans (h.descriptors.2.2.1 _ a).1.symm,win.2.2⟩

end Selection

/-- Either list can be empty. Even the body of an arbitrary unavailable
solver can be embedded here, since the physical test skips that image. -/
theorem empty (pos : 0 < r.c.q) (nil : r.u = 0 ∨ r.v = 0) (e : Entry r s.mem)
    (live : s.halted = false) (here : Guest.Placed P s.pc (program s.pc r.c Z)) :
    let k := 5*(n-hot r.c n)+8*n+86
    ∃ z, run P k s = PMF.pure z ∧ z.time ≤ s.time + price r P Z 0 s ∧ Return r Z s 0 z ∧
      z.mem 217 = ((r.F+1 : ℕ) : ℤ) ∧ z.mem 225 = ((r.F+1+n : ℕ) : ℤ) ∧
      Edge.RowAt z.mem (r.F+1) (0 : Coeff n) ∧ Guest.Clean (r.F+1+n) z.mem ∧
      z.mem 33 = 0 ∧ z.mem 220 = 0 := by
  intro k
  obtain ⟨small,ticks,_,zero⟩ := OrientFork.empty_ticks (r := r) nil
  obtain ⟨μ,h⟩ := small_only id 0 pos small e live here
  obtain ⟨z,eq,path,post,ptr,top,first⟩ := h.sparse small
  have time := (h.stage.post ⟨r.choice,z,18+(r.sparseTicks+5)⟩
    (by rw [eq,PMF.mem_support_pure_iff])).2
  have cnt : r.count = 0 := Nat.mul_eq_zero.mpr nil
  rw [show 18+(r.sparseTicks+5) = k by unfold k; omega] at path
  rw [zero] at post
  simp only [cnt,Nat.zero_mul,Nat.add_zero] at ptr top
  have row := post.row
  have fresh := post.clean
  rw [ptr,Int.toNat_natCast] at row
  rw [top,Int.toNat_natCast] at fresh
  rcases first.2 with miss|hit
  · exact ⟨z,path,time,post,ptr,top,row,fresh,miss.2.2⟩
  · exact (hit.1.ne' cnt).elim

#print axioms Selection.descriptors
#print axioms Selection.missing
#print axioms Selection.selected
#print axioms Selection.only_left
#print axioms Selection.only_right
#print axioms Selection.both
#print axioms Selection.tie
#print axioms empty
end CVPRelease.PairEnd
