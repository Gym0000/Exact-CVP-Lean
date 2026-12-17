import ExactCVP.ReleaseHotEntry

/-! # Two complete list constructions over one sampled tag -/
namespace CVPRelease.HotPair

open LinftySVP.Algorithm (State Memory Program)
open ListHeaders (Side Call Retained inherited)
open HotSetup (finish shift)
open Spec (Basis Coeff)
open TapeRAM (Tape)
open FlagImage (Stage)
open SpineLaw (Rows)
open ActualTags (bitLift)
open HotFrames (LeftStart RightStart Return free Done total wordBound)

variable {m n p f b F time space H : ℕ} {B : Basis m n} {t : Fin m → ℚ} {w : Tape n}
    {x z u : State} {c : Call} {us : Rows n} {side : Side} {P : Program}

def lists (pc : ℕ) :=
  HotFrames.program (ListInvoke.warm .left) (ListInvoke.warm .right) pc

theorem lists_length (pc : ℕ) : (lists pc).length = 20979 := by
  rw [lists,HotFrames.program_length,ListInvoke.warm_length,ListInvoke.warm_length];rfl

def allowance (F space : ℕ) := F+18+space+8+space

def listPC (side : Side) (pc : ℕ) : ℕ :=
  match side with
  | .left => pc+61
  | .right => HotFrames.rightPC (ListInvoke.warm .left) pc

def Budget (P : Program) (B : Basis m n) (t : Fin m → ℚ) (w : Tape n)
    (p f : ℕ) (c : Call) (us : Rows n) (pc time space : ℕ) : Prop :=
  ∀ (side : Side) (F : ℕ) (u : State),
    finish f m n ≤ F → F+space ≤ allowance (finish f m n) space → u.pc = listPC side pc →
    let a := side.args p f m n (atFree c F)
    let d := side.view f B t w
    let y := side.query B t w
    let D := ListInvoke.request a d B y u.mem
    ListInvoke.Start side.variant a d B t y u → D.us = us →
    ∃ bill, ListInvoke.Rated bill side.variant a d B y u P ∧
      ListSpine.HotFee D F bill.extra (F+space) bill.finish (u.pc+24) ∧
      ListInvoke.cost bill side.variant a d B y u ≤ time

theorem one (h : Setup B t w p f b us c x z)
    (pay : Budget P B t w p f c us z.pc time space)
    (old : Retained (finish f m n) z.mem u.mem)
    (keep : ∀ i ∈ inherited side, u.mem i = z.mem i)
    (cursor : u.mem 212 = (F:ℤ)) (clean : Guest.Clean F u.mem) (live : u.halted = false)
    (pc : u.pc = listPC side z.pc)
    (site : Guest.Placed P u.pc (ListInvoke.warm side.variant u.pc))
    {k : ℕ} (high : finish f m n ≤ F)
    (room : F+space+k ≤ allowance (finish f m n) space) :
    ∃ μ, Stage P u time (law side B t w c us)
      (Return (ListInvoke.warm side.variant) u F (allowance (finish f m n) space) k) μ := by
  obtain ⟨start,rows,eq⟩ := enter h old keep cursor clean live
  obtain ⟨bill,rate,fee,upper⟩ := pay side F u high ((Nat.le_add_right ..).trans room) pc start rows
  rw [← side.duration] at fee
  obtain ⟨μ,r⟩ := ListInvoke.hot start rate fee site
  refine ⟨μ,r.segment.weaken upper,r.law.trans eq,?_⟩
  intro e he
  exact ⟨handback (r.post e he).1 start.input.high room,
    (r.post e he).2.trans (Nat.add_le_add_left upper _)⟩

noncomputable def pairLaw (B : Basis m n) (t : Fin m → ℚ) (w : Tape n) (c : Call) (us : Rows n) :=
  HotFrames.ordered (law .left B t w c us) (law .right B t w c us)

theorem build (h : Setup B t w p f b us c x z)
    (pay : Budget P B t w p f c us z.pc time space)
    (site : Guest.Placed P z.pc (lists z.pc)) :
    let F := finish f m n
    let H := allowance F space
    ∃ μ, Stage P z (total H (wordBound H z.mem) time time)
      (pairLaw B t w c us)
      (Done (ListInvoke.warm .left) (ListInvoke.warm .right) z m F H (shift f m n) (bitLift w)) μ := by
  intro F H
  have start := HotFrames.cached_input h.ready
    (h.ready.again.high.trans (ListHeaders.rows_base h.rows))
  have room : F+18 ≤ H := by unfold H allowance;omega
  have fit := start.fits (H:=H) ((Nat.le_add_right ..).trans room) (HotFrames.saved_fits _)
  obtain ⟨μ,result⟩ := execute (L:=ListInvoke.warm .left) (R:=ListInvoke.warm .right)
    (p:=law .left B t w c us) (r:=law .right B t w c us) (B:=time) (C:=time) (k:=space)
    start h.positive room fit (le_max_right ..) h.ready.live site
    (by
      intro a live pc boot here
      exact one h pay boot.stock.prior (left_keep boot) boot.cursor boot.clean live pc here
        (Nat.le_add_right ..) (by unfold allowance;omega))
    (by
      intro G xs a low cap live pc boot here
      exact one h pay boot.stock.prior (right_keep boot) boot.cursor boot.clean live pc here
        (by change F ≤ _;omega) (by rw [Nat.add_zero];exact cap))
  exact ⟨μ,result.stage⟩

#print axioms lists
#print axioms lists_length
#print axioms one
#print axioms build
end CVPRelease.HotPair
