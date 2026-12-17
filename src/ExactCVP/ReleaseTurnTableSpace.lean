import ExactCVP.ReleaseTurnTableCost
import ExactCVP.ReleaseTurnTableTraffic

/-! # Transient data and sparse peak space at any placement -/

namespace CVPRelease.TurnTable

open LinftySVP.Algorithm (Memory addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun)

variable {u : Memory} {X c Y h N f n : ℕ}

open LinftySVP.Algorithm (space run_one)
open GridRAM (WriteBound)
variable {P : Program} {x z v : State} {j : ℕ}

/-- Seven low scratch words, two header cells, the frontier and control. -/
theorem writes_card (hf : 258 ≤ f) : (writes f n).card = 3*n+11 := by
  let low := rg 20 7 ∪ {150,151,212,256}
  have eq : writes f n = low ∪ rg f (3*n) := by
    ext i
    simp only [mem_writes, low, Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton]
    omega
  have sep : Disjoint low (rg f (3*n)) := by
    apply Finset.disjoint_left.mpr
    intro i h1 h2
    simp only [low, Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    omega
  rw [eq, Finset.card_union_of_disjoint sep, show low.card = 11 by decide]
  simp [rg, Nat.add_comm]

def wordBudget (b : ℕ) := 2*(b+10)+1

def extraSpace (T b : ℕ) := (3*T+11)*(b+8+wordBudget b+1)

theorem writes_bound (hf : 258 ≤ f) (args : Inputs X c Y h N x.mem) (free : x.mem 212 = (f:ℤ))
    (path : ExactRun (window X c Y h N f) text x.mem u (ticks c h N) (writes f (count c h N)))
    (live : x.halted = false) (here : At P x.pc (code x.pc)) :
    WriteBound P x (ticks c h N) (wordBudget (inputBits X c Y h N f)) := by
  let W := window X c Y h N f
  have lim : Limits W X c Y h N := limits hf
  have seen := observed hf args free P x rfl live here
  have steps : Steps W text x.mem u (trace X c Y h N f).length := by
    rw [trace_length]; exact path.steps
  have fit := trace_fit (f := f) lim
  have bound := regular.write_bound steps live here seen fit
  rw [trace_length, text_size] at bound
  have width : (W.env 57).width ≤ inputBits X c Y h N f + 10 := by
    have hi := lim.room
    rw [Window.env, max_eq_left (by omega : 57 ≤ W.hi)]
    change 0+W.hi.size+2 ≤ _
    have wh : W.hi.size ≤ inputBits X c Y h N f+8 := window_bits ..
    omega
  intro i hi y hy op fetch a hit w hw
  apply (bound i hi y hy op fetch a hit w hw).trans
  unfold wordBudget
  omega

namespace Placed

variable (p : Placed P x z X c Y h N f)
  (hf : 258 ≤ f) (small : WriteBound P x (ticks c h N) (wordBudget (inputBits X c Y h N f)))
include p hf small

theorem space_at (le : j ≤ ticks c h N) (hv : v ∈ (run P j x).support) :
    space v.mem ≤ space x.mem + extraSpace (count c h N) (inputBits X c Y h N f) := by
  let W := window X c Y h N f
  have cap : ∀ i ∈ writes f (count c h N), i ≤ W.hi := by
    intro i hit
    rw [mem_writes] at hit
    simp only [W, window]
    omega
  have bound := DenomRAM.space_frame (p.frame.frame j le v hv) cap (small.changed le hv)
  rw [writes_card hf] at bound
  have hi : addressBits W.hi ≤ inputBits X c Y h N f + 8 := window_bits ..
  apply bound.trans
  unfold extraSpace
  gcongr

theorem peak_at (le : j ≤ ticks c h N) (hv : v ∈ (run P j x).support) :
    v.peak ≤ max x.peak (space x.mem + extraSpace (count c h N) (inputBits X c Y h N f)) := by
  induction j generalizing v with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hv
    exact le_max_left _ _
  | succ j ih =>
    have cap := p.space_at hf small le hv
    rw [run_add] at hv
    obtain ⟨w,hw,hv⟩ := (PMF.mem_support_bind_iff _ _ _).mp hv
    rw [run_one] at hv
    exact (DenomRAM.step_peak hv).trans
      (max_le (ih (Nat.le_of_succ_le le) hw) (cap.trans (le_max_right ..)))

theorem peak :
    z.peak ≤ max x.peak (space x.mem + extraSpace (count c h N) (inputBits X c Y h N f)) :=
  p.peak_at hf small le_rfl (by rw [p.law]; simp)

end Placed

#print axioms wordBudget
#print axioms extraSpace
#print axioms writes_card
#print axioms writes_bound
#print axioms Placed.peak

end CVPRelease.TurnTable
