import ExactCVP.ReleaseTurnStackCall

/-! # Two actual stacked frames and the handoff from 212 to 129 -/

namespace CVPRelease.TurnStack

open LinftySVP.Algorithm (Program State Memory run run_add bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg Checked)

open CVPRelease.Flow (Exit Segment)
open FlagImage (Stage)
open Spec (Coeff)
open OrientFork (Resident)

open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Named.Op (lower)

variable {F H B n : ℕ} {rs us : List Reg} {body : Text} {P : Program} {s a b t : State}
    {p : PMF (Coeff n)} {μ ν : PMF (Exit (Coeff n))} {x : Coeff n}

/-- Two possibly overlapping register banks. The inner call restores the outer anchor
and protected region, so that the outer pop can operate without a saved low pointer. -/
theorem nested (outer : Valid rs) (inner : Valid us) (entry : Entry F s.mem)
    (live : s.halted = false) (here : At P s.pc (code (call rs (call us body)) s.pc))
    (middle : ∀ a b : State, Pushed F rs s.mem a.mem → Pushed (top F rs) us a.mem b.mem →
      Entry (top (top F rs) us) b.mem → b.halted = false → At P b.pc (code body b.pc) →
      ∃ μ, Stage P b B p (Ends body b (top (top F rs) us)) μ) :
    ∃ a b μ ν ρ, CallRun P us body a (top F rs) p b B μ ν ∧
      CallRun P rs (call us body) s F p a
        (allowance (top F rs) us (width us a.mem) B (returnWidth μ)) ν ρ := by
  obtain ⟨put, site, last⟩ := split_site here
  obtain ⟨a, pre, saved⟩ := push_placed outer entry.high entry.cursor live put
  rw [← pre.next] at site last
  obtain ⟨b, μ, ν, sub⟩ := call_stage (p := p) (B := B) inner (saved.entry entry.clean)
    pre.live site (fun b q h e => middle a b saved h e q.live)
  obtain ⟨ρ, result⟩ := close_call outer pre saved sub.guest_again last
  exact ⟨a, b, μ, ν, ρ, sub, result⟩

/-- The short transfer is the actual Transfers block with one link. -/
def feed : Ops := Transfers.ops [(r[129], r[212])]

def adapt (body : Text) : Text := .seq (block feed) (bridge body)
def switchCall (rs : List Reg) (body : Text) : Text := call rs (adapt body)

def adaptCost (H w B : ℕ) := cost (H+1) 0 2 + bridgeCost H w B

theorem adapt_size (body : Text) :
    (lowered (adapt body)).size = 2 + (5 + ((lowered body).size + 5)) := by
  change (lowered (block feed)).size + (lowered (bridge body)).size = _
  rw [size, bridge_size]
  rfl

theorem feed_checked {m : Memory} (entry : Entry H m) :
    ∃ v, Checked (win (H+1) 0) feed m v {20, 129} ∧ v 129 = (H : ℤ) := by
  have hi := entry.high
  have wp : addressBits H ≤ ((win (H+1) 0).env 0).width := address_word (Nat.le_succ _)
  change ∃ v, Checked _ [.const r[20] 0, .add r[129] r[212] r[20]] m v _ ∧ _
  refine ⟨_, ⟨?_, ?_, rfl⟩, ?_⟩
  · simp [safeBlock, safeOp, lower, Op.instruction, Op.eval, Finsupp.update_apply,
      memoryAddresses, operands, entry.cursor, wp]
    simp only [win]; omega
  · simp [writesIn, lower, Op.writeAddress]
  · simp [evalBlock, lower, Op.eval, Finsupp.update_apply, entry.cursor]

theorem feed_placed (entry : Entry H s.mem) (live : s.halted = false)
    (here : Guest.Placed P s.pc (image feed)) :
    ∃ a, Paid P feed (H+1) 0 {20, 129} s a ∧ a.mem 129 = (H : ℤ) := by
  obtain ⟨_, c, out⟩ := feed_checked entry
  obtain ⟨a, paid, eq⟩ := placed c live here
  exact ⟨a, paid, eq.symm ▸ out⟩

/-- Facts available to a guest after push, feed and backup. -/
structure Handoff (P : Program) (F : ℕ) (rs : List Reg) (s z : State) : Prop where
  path : ∃ a b, Paid P (pushOps rs) (top F rs) (width rs s.mem) (pushWrites F rs) s a ∧
    Pushed F rs s.mem a.mem ∧ Paid P feed (top F rs+1) 0 {20, 129} a b ∧
    b.mem 129 = (top F rs : ℤ) ∧
    Paid P backup (top F rs+1) (bits (b.mem 257)) (backupWrites (top F rs)) b z ∧
    Backed (top F rs) b.mem z.mem
  clean : Guest.Clean (top F rs+1) z.mem

theorem Handoff.layout (h : Handoff P F rs s t) :
    t.halted = false ∧ t.pc = s.pc + ticks rs + 2 + 5 ∧ t.mem 129 = ((top F rs+1 : ℕ) : ℤ) ∧
      t.mem (top F rs) = (F : ℤ) ∧ Saved F rs s.mem t.mem ∧
      (∀ j, 120 ≤ j → j < 200 → j ≠ 129 → t.mem j = s.mem j) ∧
      ∀ j, 258 ≤ j → j < F → t.mem j = s.mem j := by
  obtain ⟨a, b, pre, saved, pass, _, paid, backed⟩ := h.path
  have hi := saved.high
  have up : F < top F rs := by unfold top; omega
  have fr (j : ℕ) (other : j ≠ 20 ∧ j ≠ 21 ∧ j ≠ 129 ∧ j ≠ top F rs) :
      t.mem j = a.mem j :=
    (paid.frame _ (by simp [backupWrites]; omega)).trans (pass.frame _ (by simp; omega))
  have anc : b.mem 257 = (F : ℤ) := (pass.frame _ (by decide)).trans saved.anchor
  refine ⟨paid.live, ?_, backed.cursor, backed.saved.trans anc, saved.keep ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [paid.next, pass.next, pre.next, push_length]; rfl
  · exact fr _ (by omega)
  · intro j lo lt
    exact fr _ (by omega)
  · intro j lo lt ne
    exact (fr j (by omega)).trans (pre.frame _ (by rw [mem_push, mem_control]; omega))
  · intro j lo lt
    exact (fr j (by omega)).trans (pre.frame _ (by rw [mem_push, mem_control]; omega))

/-- A stack caller of a guest that may destroy 257. Its first free word
moves past both the frame and the separate backup. -/
theorem switch_stage (ok : Valid rs) (entry : Entry F s.mem) (live : s.halted = false)
    (here : At P s.pc (code (switchCall rs body) s.pc))
    (middle : ∀ z : State, Handoff P F rs s z → At P z.pc (code body z.pc) →
      ∃ μ, Stage P z B p (SwitchEnds body z (top F rs)) μ) :
    ∃ a μ ν, CallRun P rs (adapt body) s F p a
      (adaptCost (top F rs) (addressBits F) B) μ ν := by
  apply call_stage ok entry live here
  intro a pre saved space site
  unfold code adapt at site
  have first := site.first
  have rest := site.second
  rw [fixed] at first
  rw [size] at rest
  obtain ⟨b, pass, ptr⟩ := feed_placed space pre.live first
  rw [← pass.next] at rest
  have clean : Guest.Clean (top F rs) b.mem := by
    have := space.high
    intro j hj
    exact (pass.frame _ (by simp; omega)).trans (space.clean j hj)
  obtain ⟨z, μ, ν, _, _, _, stage, _⟩ := bridge_stage (p := p) (B := B)
    (body := body) space.high ptr pass.live rest (fun z paid backed =>
      middle z ⟨⟨a, b, pre, saved, pass, ptr, paid, backed⟩, backed.clean clean⟩)
  have same : b.mem 257 = (F : ℤ) := (pass.frame _ (by decide)).trans saved.anchor
  rw [same] at stage
  obtain ⟨ρ, both⟩ := stage.before pass.localRun
  refine ⟨ρ, post_of_stage both ?_⟩
  intro x y g
  refine ⟨g.live, ?_, ⟨⟨g.result.anchor.trans (pass.frame _ (by decide)), ?_⟩, g.result.row⟩⟩
  · rw [g.pc, pass.next]
    change a.pc + feed.length + _ = a.pc + ((lowered (block feed)).size + _)
    rw [size, Nat.add_assoc]
  · intro i lo lt
    exact (g.result.prior i lo lt).trans (pass.frame _ (by simp; omega))

#print axioms feed
#print axioms adapt
#print axioms switchCall
#print axioms nested
#print axioms Handoff.layout
#print axioms switch_stage

end CVPRelease.TurnStack
