import ExactCVP.ReleaseLevelReuse

/-! # The concrete row encodings consumed by the physical reverse sampler -/
namespace CVPRelease.LevelReuse
open CVP.BinaryFiber CVPBase RationalChart GramCore
open RSA.RAM.Lib
open LinftySVP.Algorithm (Memory)

variable {m d r k : ℕ} (C : Cache (15*d+r)) (M : Maps (15*d) r) (J : ℕ)
    {B : Spec.Basis m (15*d+r)} (t : Fin m → ℚ)

def words (i : Fin (15*d+r)) := CenterRAM.rowWords (initial C M J i) (row C M J i)

def widths (hk : k ≤ 15*d+r) (Q : ℚ) : Fin k → ℚ :=
  fun i => variance C M J (i.castLE hk) Q

def rows (hk : k ≤ 15*d+r) : List ℤ :=
  (List.ofFn fun i : Fin k => words C M J (i.rev.castLE hk)).flatten

theorem scalar (hB : LinearIndependent ℚ B.col) (i : Fin (15*d+r)) :
    let F := prepare B t
    let A := levelMatrix B M J
    0 < divisor F M J i ∧ initial F M J i = gsCoordinate A i t ∧
    row F M J i = CenterBits.laterRow i (gsCoeff A i) ∧ square F M J i = gsLengthSq A i := by
  obtain ⟨pd,x,_,e⟩ := read t M J i i hB
  refine ⟨pd,x,?_,e⟩
  funext j
  rw [row,CenterBits.laterRow,(read t M J i j hB).2.2.1]

theorem words_eq (hB : LinearIndependent ℚ B.col) (i : Fin (15*d+r)) :
    let A := levelMatrix B M J
    words (prepare B t) M J i =
      CenterRAM.rowWords (gsCoordinate A i t) (CenterBits.laterRow i (gsCoeff A i)) := by
  obtain ⟨_,a,b,_⟩ := scalar M J t hB i
  rw [words,a,b]

theorem widths_eq (hB : LinearIndependent ℚ B.col) (hk : k ≤ 15*d+r) (Q : ℚ) :
    widths (prepare B t) M J hk Q = levelWidthSq B M J hk Q := by
  funext i
  rw [widths,variance,Exact.div_eq,(scalar M J t hB _).2.2.2,levelWidthSq,widthSq_eq]

theorem rows_length (hk : k ≤ 15*d+r) :
    (rows C M J hk).length = k*(2+2*(15*d+r)) := by
  simp only [rows, List.length_flatten,List.map_ofFn,Function.comp_def,List.sum_ofFn,words,CenterRAM.rowWords_length]
  simp

theorem resident (hB : LinearIndependent ℚ B.col) (hk : k ≤ 15*d+r)
    (y : Fin (15*d+r-k) → ℤ) (i : Fin k) (state : Fin k → ℤ)
    {u : Memory} {a z : ℕ}
    (hdr : u 248 = ((15*d+r:ℕ):ℤ)) (rp : u 249 = (a:ℤ)) (vp : u 250 = (z:ℤ))
    (coeff : WordsAt u a (words (prepare B t) M J (i.castLE hk)))
    (suffix : WordsAt u z (vw (ChartBasis.concat (15*d+r) state y))) :
    CenterRAM.LevelResident u a z B M J hk t y i state := by
  rw [words_eq M J t hB] at coeff
  exact CenterRAM.resident_iff.mpr ⟨hdr,rp,vp,coeff,suffix⟩

#print axioms widths
#print axioms words
#print axioms rows
#print axioms resident
end CVPRelease.LevelReuse
