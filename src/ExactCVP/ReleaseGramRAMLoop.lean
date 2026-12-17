import ExactCVP.ReleaseGramRAMStage

/-!
# Repeated pivots

The body has a variable duration because each step freezes one more
column. The countdown equals both the number of remaining pivots and the
size of the next batch. The final failed test takes three instructions.
-/

namespace CVPRelease.GramRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Column dot blend project)
open Edge (ExactRun Fits RowAt)
open LinftySVP.Algorithm renaming bits → ramBits, addressBits → addrBits, Memory → Mem,
  Program → Prog, State → RamState, run → ramRun
open GramCore (Data)
open Edge (TableAt FitsTable)
open GramCore (Table step)

variable {W : Window} {s u : Mem} {p q m n w k : ℕ} {A : Data m n} {t : Column m}
  {T : Table m n}

def gramTicks (m : ℕ) : ℕ → ℕ
  | 0 => 3
  | l+1 => 1 + stageTicks m (l+1) + 2 + gramTicks m l

theorem gram_rate (m n : ℕ) :
    2*gramTicks m n = n*(n+1)*(23*m+17) + 2*n*(10*m+24) + 6 := by
  induction n with
  | zero => simp [gramTicks]
  | succ n ih =>
    rw [gramTicks, stage_rate, Nat.mul_add, ih]
    ring

/-- A caller may use any a priori bounds on the tables at the live cuts.
Below we also supply a bound from the entry data alone. -/
def AtCuts (W : Window) (A : Data m n) (t : Column m) : Prop :=
  ∀ i : Fin n, ∃ w, Small w A t ∧ ScaleFits w (GramCore.run A t i.val) ∧ 3*w ≤ W.width

theorem gram_suffix (lay : GramLayout W p q m n) (wide : AtCuts W A t)
    (left k : ℕ) (total : k+left = n) (input : Snapshot p q A t (GramCore.run A t k) k s) :
    ∃ u, ExactRun W gramText s u (gramTicks m left) (gramWrites p m n) ∧
      Snapshot p q A t (GramCore.run A t n) n u ∧ u ctl = 1 := by
  have hc : ctl ∈ gramWrites p m n :=
    Finset.mem_union_left _ (mem_stageLocal.mpr (.inr (.inr (.inr rfl))))
  induction left generalizing s k with
  | zero =>
    have eq : k = n := by omega
    subst k
    have off : ¬ 0 < s 216 := by rw [input.count]; simp
    have word : ramBits (s 216) ≤ (W.env 0).width := by
      rw [input.count, Nat.sub_self]
      exact Nat.zero_le _
    exact ⟨_, ⟨Steps.whileDone (r := 216) off lay.room word,
      (SameOutside.refl _ s).update hc 1,
      prefixIn_whileDone (r := 216) off hc⟩, input.control lay, by simp⟩
  | succ l ih =>
    let i : Fin n := ⟨k, by omega⟩
    obtain ⟨w, hx, hy, width⟩ := wide i
    have on : 0 < s 216 := by rw [input.count]; omega
    have word : ramBits (s 216) ≤ (W.env 0).width := by
      rw [input.count]
      exact address_word ((Nat.sub_le ..).trans lay.count)
    obtain ⟨a, stage, out⟩ := stage_exact i lay input hx hy width
    have cut : Snapshot p q A t (GramCore.run A t (k+1)) (k+1) a := by
      rw [show k = i.val from rfl, GramCore.run_succ]
      exact out
    obtain ⟨u, tail, done, control⟩ := ih (k+1) (by omega) (cut.control lay)
    have body := stage.enlarge (stage_sub_gram p m i)
    rw [show n-i.val = l+1 by dsimp [i]; omega] at body
    rw [gramTicks]
    exact ⟨u, ⟨Steps.whileMore (r := 216) on lay.room word body.steps tail.steps,
      (body.frame.update hc 1).trans tail.frame,
      prefixIn_whileMore (r := 216) on hc body.steps body.writes tail.writes⟩, done, control⟩

#print axioms gramTicks
#print axioms gram_rate
#print axioms gram_suffix

end CVPRelease.GramRAM
