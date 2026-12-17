import ExactCVP.ReleaseGramAdvance

/-! # Logarithmic widths for all replays, before and after the size pass -/
namespace CVPRelease.GramRebase
open Spec (Basis cvpBits)
open GramCore
open Greedy (changes replay)
open LinftySVP.Algorithm (bits bits_mul_bound)
open InputBounds (W)
open CVP.Parameters (HasRate Cost)
open LinkRate (const_rate scale_rate mul_zero_rate length_rate addressBits_rate)
open GramRAM (Small dotWidth)
open Edge (FitsTable)

variable {m n L w : ℕ} {A : Basis m n} {t : Fin m → ℚ} {X : Data m n} {y : Column m}
    {D : ℤ}

def stageWidth (L : ℕ) := 2*W L + L
def rawWidth (L : ℕ) := 2*stageWidth L + L
def cacheWidth (L : ℕ) := GramInteger.storeBits L L (rawWidth L) + L + 3

theorem stage_rate : HasRate (fun _ L => stageWidth L) 0 :=
  (scale_rate 2 InputBounds.W_rate).add length_rate

theorem raw_rate : HasRate (fun _ L => rawWidth L) 0 :=
  (scale_rate 2 stage_rate).add length_rate

theorem cache_rate : HasRate (fun _ L => cacheWidth L) 0 := by
  have r := length_rate.add (const_rate 1)
  simp only [cacheWidth,GramInteger.storeBits_eq]
  exact ((((SvcRate.pow_rate r 2).add (mul_zero_rate r
    (length_rate.add (scale_rate 2 raw_rate)))).add (const_rate 1)).add length_rate).add
      (const_rate 3)

theorem mul_small {U : Tiny.Change n} (orig : Small w X y) (u : FitsTable w U)
    (hn : n ≤ L) : Small (2*w+L) (multiply X U) y := by
  have sn := (Nat.size_le.mpr Nat.lt_two_pow_self : n.size ≤ n).trans hn
  refine ⟨fun i r => ?_,fun j => (orig.2 j).trans (by omega)⟩
  exact (GramRAM.dot_bits (w:=w) (v:=fun j => X j r) (x:=fun j => U j i)
    (fun j => orig.1 j r) (fun j => u j i)).trans (Nat.add_le_add_left sn _)

theorem bounded (h : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (small : Small (rawWidth L) X y) (hm : m ≤ L) (hn : n ≤ L) :
    let C := cache D X y
    FitsTable (cacheWidth L) C.entries ∧ Edge.Fits (cacheWidth L) C.target ∧
    (∀ j, Backsolve.Small (cacheWidth L) C.entries (fun i => C.entries i j) (fun _ => 0)) ∧
    (∀ a, Backsolve.Small (cacheWidth L) C.entries C.target (Backsolve.digits n a)) := by
  intro C
  have le : GramInteger.storeBits m n (rawWidth L) ≤ cacheWidth L := by
    apply le_trans (b := GramInteger.storeBits L L (rawWidth L))
    · rw [GramInteger.storeBits_eq,GramInteger.storeBits_eq]
      gcongr
    · unfold cacheWidth; omega
  have all := GramInteger.run_bounded (B := rawWidth L) (h.independent full) small.1 small.2 n
  have cells : FitsTable (cacheWidth L) C.entries :=
    fun i j => (all.pairing i _ (small.1 j)).trans le
  have target : Edge.Fits (cacheWidth L) C.target := fun i => (all.pairing i _ small.2).trans le
  exact ⟨cells,target,fun j => ⟨cells,fun i => cells i j,fun _ => Nat.zero_le _⟩,
    fun a => ⟨cells,target,fun i => (Backsolve.digit_fits n a i).trans (by unfold cacheWidth; omega)⟩⟩

variable (t) (x : Greedy.Tapes n) (full : LinearIndependent ℚ A.col)
include full

theorem stage_small (k : ℕ) :
    Small (stageWidth (cvpBits A t).length) (current A t x k) (GramScale.rhs A t) := by
  have shape := InputBounds.input full t
  have low := (CacheRAM.wire_small A t).widen (InputBounds.length_le_W _)
  exact mul_small low ((shape.state x k).changeSize) shape.cols

theorem raw_small (i : Fin n) :
    let L := (cvpBits A t).length
    let X := current A t x i.val
    let U := pivotBlock A x i
    FitsTable (W L) U ∧ Small (rawWidth L) (multiply X U) (GramScale.rhs A t) := by
  intro L X U
  have size := InputBounds.input full t
  have piv := (size.step x i).pivot
  have u : FitsTable (W L) U := FlagBound.block_bits i (changes A x i)
    (InputBounds.W_pos L) piv
  exact ⟨u,mul_small (stage_small t x full i.val)
    (fun r j => (u r j).trans (by unfold stageWidth; omega)) size.cols⟩

theorem query_small (i : Fin n) :
    let L := (cvpBits A t).length
    let X := current A t x i.val
    let y := GramScale.rhs A t
    let D : ℤ := Twice.inputDen A t
    FitsTable (cacheWidth L) (projected X y i.val) ∧
      bits (scale X y D i.val) ≤ cacheWidth L := by
  intro L X y D
  have clean := InputBounds.input full t
  have hm : m ≤ L := clean.rows
  have hn : n ≤ L := clean.cols
  have data := stage_small t x full i.val
  have ind := (at_stage t x full i.val).independent (Greedy.replay_represents A x full i.val).independent
  have all := GramInteger.run_bounded (B := stageWidth L) ind data.1 data.2 i.val
  have wd : stageWidth L ≤ rawWidth L := by unfold rawWidth; omega
  have le : GramInteger.storeBits m n (stageWidth L) ≤ GramInteger.storeBits L L (rawWidth L) := by
    rw [GramInteger.storeBits_eq,GramInteger.storeBits_eq]
    gcongr
  have hd := (CacheRAM.wire_den A t).2
  exact ⟨fun r j => (all.cols (Pick.offset i.val j) r).trans (le.trans (by unfold cacheWidth; omega)),
    (bits_mul_bound _ _).trans ((Nat.add_le_add (all.denom.trans le) hd).trans
      (Nat.le_add_right _ 3))⟩

#print axioms stage_small
#print axioms raw_small
#print axioms query_small
#print axioms cache_rate
end CVPRelease.GramRebase
