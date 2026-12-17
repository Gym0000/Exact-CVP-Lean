import ExactCVP.ReleaseIssuedClipAsk

/-!
# Separate no-call arm

Register 227 selects service or local work. On the latter arm a real
test of 220 distinguishes padding from a rejected pivot. The local tag
in 216 represents absence or a present zero, as in NetTape.serve. Both
arms clear the parser flag, install 214 and fill the destination.
-/

namespace CVPRelease.IssuedClip

open LinftySVP.Algorithm (Memory Program State bits addressBits)
open LinftySVP.Algorithm.Structured (fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun)
open Spec (Coeff)

def markText : Text :=
  .ifPos ⟨220,by decide⟩ (.atom (.const ⟨216,by decide⟩ 1)) (.atom (.const ⟨216,by decide⟩ 0))

def localOps : Ops :=
  [.const ⟨20,by decide⟩ 1, .mul ⟨214,by decide⟩ ⟨245,by decide⟩ ⟨20,by decide⟩,
   .const ⟨2,by decide⟩ 0]

def localText : Text := .seq markText (.seq (block localOps) (ClipRAM.zeroText ⟨231,by decide⟩ ⟨214,by decide⟩))
def localProgram (pc : ℕ) : Program := fragment ctl (lowered localText) pc
def localWrites (o n : ℕ) : Finset ℕ :=
  {2,214,216} ∪ ClipRAM.zeroWrites o n
def localTicks (n : ℕ) (active : Bool) := (if active then 2 else 4) + (3 + ClipRAM.zeroTicks n)

theorem local_size : (lowered localText).size = 20 := rfl
theorem local_clean : RSA.Machine.Primitives.coinFree (lowered localText) = true := rfl

theorem local_length (pc : ℕ) : (localProgram pc).length = 20 := by
  rw [localProgram,fragment_length,local_size]

theorem mem_local {i o n : ℕ} : i ∈ localWrites o n ↔
    i = 2 ∨ i = 214 ∨ i = 216 ∨ (20 ≤ i ∧ i < 25) ∨ i = 256 ∨ o ≤ i ∧ i < o+n := by
  simp only [localWrites,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,ClipRAM.mem_zero]
  omega

variable {W : Window} {s t : Memory} {o n : ℕ} {active : Bool}

theorem mark_exact (room : 256 < W.hi) (status : s 220 = if active then 1 else 0) :
    ∃ t, ExactRun W markText s t (if active then 2 else 4) {216,256} ∧
      t 216 = if active then 1 else 0 := by
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  cases active
  · have off : s 220 = 0 := status
    have path := KernelRAM.constant (s := s) (E := {216,256}) ⟨216,by decide⟩ 0 room
      (by decide) (Nat.zero_le _)
    exact ⟨_,KernelRAM.branch_off (r := ⟨220,by decide⟩) room (by change ¬0 < s 220; omega)
      (by change bits (s 220) ≤ _; rw [off]; exact Nat.zero_le _) (by decide) path,
      by simp [Finsupp.update_apply,show ctl = 256 from rfl]⟩
  · have on : s 220 = 1 := status
    have path := KernelRAM.constant (s := s) (E := {216,256}) ⟨216,by decide⟩ 1 room
      (by decide) one
    exact ⟨_,KernelRAM.branch_on (r := ⟨220,by decide⟩) room (by change 0 < s 220; omega)
      (by change bits (s 220) ≤ _; rw [on]; exact one) path, by simp⟩

structure LocalResult (o n : ℕ) (active : Bool) (t : Memory) : Prop where
  flag : t 2 = 0
  ptr : t 214 = (o : ℤ)
  tag : t 216 = if active then 1 else 0
  zeros : Edge.RowAt t o (0 : Coeff n)

theorem LocalResult.value (h : LocalResult o n active t) : output n t = 0 := by
  unfold output
  rw [h.ptr,Int.toNat_natCast]
  exact funext h.zeros

/-- No query, change matrix, multiplier, scale or clean-bank requirement.
In particular this also runs when the rank is zero. -/
theorem local_exact (high : 258 ≤ o) (last : o+n ≤ W.hi)
    (status : s 220 = if active then 1 else 0) (rank : s 231 = (n : ℤ))
    (dest : s 245 = (o : ℤ)) :
    ∃ v, ExactRun W localText s v (localTicks n active) (localWrites o n) ∧
      LocalResult o n active v := by
  obtain ⟨a,mark,tag⟩ := mark_exact (W := W) (by omega) status
  have dest' := (mark.frame 245 (by decide)).trans dest
  have wo : addressBits o ≤ (W.env 0).width := address_word (i := o) (by omega)
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have init : safeBlock W localOps a := by
    simp [localOps,safeBlock,safeOp,lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,dest',wo,one]
    omega
  have wr : writesIn {20,214,2} localOps a := by
    simp [writesIn,localOps,lower,writeAddress]
  have head := ExactRun.ofBlock _ init wr
  have ptr : evalBlock localOps a 214 = (o : ℤ) := by
    simp [evalBlock,localOps,lower,eval,Finsupp.update_apply,dest']
  have len := (head.frame 231 (by decide)).trans ((mark.frame 231 (by decide)).trans rank)
  obtain ⟨v,loop,zeros⟩ := ClipRAM.zero_exact (len := 231) (dest := 214) high last
    (by decide) (by decide) len ptr
  have sm : ({216,256} : Finset ℕ) ⊆ localWrites o n := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rw [mem_local]
    omega
  have sh : ({20,214,2} : Finset ℕ) ⊆ localWrites o n := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rw [mem_local]
    omega
  have path := (mark.enlarge sm).seq ((head.enlarge sh).seq
    (loop.toExactRun.enlarge Finset.subset_union_right))
  refine ⟨v,path,⟨?_,(loop.frame 214 (by rw [ClipRAM.mem_zero]; omega)).trans ptr,
    (loop.frame 216 (by rw [ClipRAM.mem_zero]; omega)).trans
      ((head.frame 216 (by decide)).trans tag),zeros⟩⟩
  rw [loop.frame 2 (by rw [ClipRAM.mem_zero]; omega)]
  simp [evalBlock,localOps,lower,eval,Finsupp.update_apply]

theorem local_runs (high : 258 ≤ o) (last : o+n ≤ W.hi)
    (status : s 220 = if active then 1 else 0) (rank : s 231 = (n : ℤ))
    (dest : s 245 = (o : ℤ)) :
    Runs W localText s (localTicks n active) (localWrites o n) (LocalResult o n active) := by
  obtain ⟨_,path,result⟩ := local_exact high last status rank dest
  exact path.runs result

end CVPRelease.IssuedClip
