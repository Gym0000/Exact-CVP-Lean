import ExactCVP.ReleaseLabelMaterialBoundary

namespace CVPRelease.LabelMaterial

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)
open RSA.Machine.Primitives (coinFree)

/-- One optional gap-free layout, in order A, h, IDs, matrix, target,
sums, differences, keys, corrected products and difference products. -/
def consecutive (p u r m n : ℕ) : Bases :=
  let shift := p+u*n
  let ids := shift+n
  let matrix := ids+r*2
  let target := matrix+m*n
  let plus := target+m
  let minus := plus+r*n
  let label := minus+r*n
  let mid := label+r
  let delta := mid+r*m
  ⟨p,shift,ids,plus,minus,label,matrix,target,mid,delta⟩

def footprint (u r m n : ℕ) :=
  u*n+n+r*2+m*n+m+r*n+r*n+r+r*m+r*m

theorem consecutive_layout {W : Window} {p u r m n : ℕ} (high : 256 < p)
    (endpt : p+footprint u r m n ≤ W.hi) :
    Layout W (consecutive p u r m n) u r m n := by
  unfold footprint at endpt
  refine ⟨⟨⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩, ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩, ⟨?_,?_⟩, ?_, ?_, ?_, ?_⟩,
    ⟨?_,?_⟩, ⟨?_,?_⟩, ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | apply Finset.disjoint_left.mpr
      intro i h1 h2
      simp only [gathered, vectors, products, both, consecutive, Finset.mem_union, mem_rg] at h1 h2
      omega
    | simp only [consecutive]
      omega

theorem consecutive_end (p u r m n : ℕ) :
    (consecutive p u r m n).delta + r*m = p+footprint u r m n := by
  simp only [consecutive, footprint, Nat.add_assoc]

#print axioms consecutive_layout

end CVPRelease.LabelMaterial
