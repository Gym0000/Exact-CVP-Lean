import ExactCVP.ReleaseHeadRateSize

/-! # The two concrete preparation prices

Every term prices a component of the existing linked image. The common
bound also pays for the scan, so the linking choice can vary freely.
-/

namespace CVPRelease.HeadRate

open EndLeaf (Request)
open TreeHead (Args)
open ForestLoop (Batch)
open FreshForest (prepareTime)

variable {d r D c b pc : ℕ} {a : Args} {q : Request d r D c}

def portBound (b : ℕ) := 19*b + strideBound b + Nat.pow b 3 + 49

def lineBound (b : ℕ) := cacheBound b + 4*b + 6

def rowBound (b : ℕ) :=
  let w := lineBound b
  b * (24 * Nat.pow b 2 + 24*b*w + 63*b + 24*w + 68) + 7

def stepBound (b : ℕ) :=
  8 + (MatrixDraw.stepBound b b +
    (14 + (12 + (rowBound b + (29+7*(2*b + Nat.pow b 3 + 3))))))

def copyPrice (w l : ℕ) := (28 + Nat.pow (w+12) 2)*l

def wirePrice (b : ℕ) :=
  copyPrice (7*b) 8 + MatrixDraw.timeBudget b b b (b+9) +
    copyPrice (8*b+4+strideBound b) 14

def scanPrice (b : ℕ) :=
  let w := lineBound b
  ShearRAM.unitCost b w (w+2*b+5+(b+10)) * rowBound b

def portPrice (b : ℕ) :=
  let p := portBound b
  (1+3*p+Nat.pow (p+1) 2) * (29+7*p)

def clockBound (b : ℕ) :=
  wirePrice b + copyPrice (5*b+4) 12 + scanPrice b + portPrice b

/-- One price dominates the sum of the instruction and clock
allowances, as required by the stopped execution contract. -/
def prepareBound (b : ℕ) := stepBound b + clockBound b

theorem ReaderSize.frontier (s : ReaderSize q b) (x : SiteSize a pc b) :
    TreeHead.Cached.frontierBits a (15*d+r) ≤ 3*b+4 := by
  have := (Setup.size_self _).trans s.rank
  have := x.cursor
  unfold TreeHead.Cached.frontierBits
  omega

theorem ReaderSize.ports (s : ReaderSize q b) (x : SiteSize a pc b)
    (full : LinearIndependent ℚ q.A.col) (pos : 0 < q.Q) :
    TreeHead.Cached.portBound a q pc ≤ portBound b := by
  have := s.frontier x
  have := (Setup.size_self _).trans s.rank
  have := (Setup.size_self _).trans s.cut
  have := (Setup.size_self _).trans s.orig
  have := Nat.pow_le_pow_left s.orig 3
  have := s.stride full pos
  have := s.children
  have := x.marks
  have := x.code
  simp only [TreeHead.Cached.portBound, portBound, Nat.pow_eq]
  omega

theorem ReaderSize.lines (s : ReaderSize q b) (x : SiteSize a pc b)
    (full : LinearIndependent ℚ q.A.col) : TreeHead.Cached.widthBound a q ≤ lineBound b := by
  have := s.frontier x
  have := x.inner
  have := s.cache full
  unfold TreeHead.Cached.widthBound lineBound
  omega

theorem ReaderSize.rows (s : ReaderSize q b) (x : SiteSize a pc b)
    (full : LinearIndependent ℚ q.A.col) :
    TreeHead.Cached.rowPolynomial (15*d+r) (TreeHead.Cached.widthBound a q) c ≤
      rowBound b := by
  have := s.rank
  have := s.cut
  have := s.lines x full
  simp only [TreeHead.Cached.rowPolynomial,rowBound,Nat.pow_eq]
  gcongr

theorem ReaderSize.steps (s : ReaderSize q b) (x : SiteSize a pc b)
    (full : LinearIndependent ℚ q.A.col) :
    TreeHead.Cached.stepBound a q ≤ stepBound b := by
  have := s.rank
  have := x.inner
  have := (TreeHead.Cached.rows_le a q).trans (s.rows x full)
  have := s.children
  have := s.orig
  simp only [TreeHead.Cached.stepBound,TreeHead.Cached.restBound,stepBound,
    MatrixDraw.stepBound,Nat.pow_eq]
  gcongr

theorem ReaderSize.copy (s : ReaderSize q b) (x : SiteSize a pc b)
    (full : LinearIndependent ℚ q.A.col) (pos : 0 < q.Q) :
    copyPrice (TreeHead.saveWidth a d r) 8 +
      MatrixDraw.timeBudget (15*d+r) a.j a.p.size (pc.size+9) +
      copyPrice (TreeHead.wireWidth a q) 14 ≤ wirePrice b := by
  have n := s.rank
  have j := x.inner
  have p := x.cursor
  have code := x.code
  have sw : TreeHead.saveWidth a d r ≤ 7*b := by
    have := Setup.size_self d
    have := Setup.size_self r
    have := Setup.size_self a.j
    have := x.cap
    have := x.used
    have := x.concat
    have := x.left
    unfold TreeHead.saveWidth
    omega
  have ww : TreeHead.wireWidth a q ≤ 8*b+4+strideBound b := by
    have := (Setup.size_self _).trans n
    have := (Setup.size_self _).trans s.orig
    have := (Setup.size_self _).trans s.cut
    have := s.stride full pos
    have := x.marks
    have := s.children
    unfold TreeHead.wireWidth
    omega
  simp only [wirePrice,copyPrice,MatrixDraw.timeBudget,MatrixDraw.stepBound,MatrixDraw.rate,
    MatrixDraw.addressBound,Nat.pow_eq]
  gcongr

theorem ReaderSize.scan (s : ReaderSize q b) (x : SiteSize a pc b)
    (full : LinearIndependent ℚ q.A.col) :
    let n := 15*d+r
    let w := TreeHead.Cached.widthBound a q
    ShearRAM.unitCost n w (w+2*n+5+(pc.size+10)) * TreeHead.Cached.rowPolynomial n w c ≤
      scanPrice b := by
  have := s.rank
  have := s.lines x full
  have := x.code
  refine Nat.mul_le_mul ?_ (s.rows x full)
  simp only [ShearRAM.unitCost,Nat.pow_eq]
  gcongr

theorem ReaderSize.clock (s : ReaderSize q b) (x : SiteSize a pc b)
    (full : LinearIndependent ℚ q.A.col) (pos : 0 < q.Q) :
    TreeHead.Cached.polynomial a q pc ≤ clockBound b := by
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (s.copy x full pos) ?_)
    (s.scan x full)) (TreeHead.fee_mono (s.ports x full pos))
  have := (Setup.size_self _).trans s.rank
  have := (Setup.size_self _).trans s.cut
  have := s.frontier x
  exact Nat.mul_le_mul_right 12 (Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) 2) _)

/-- The direct price omits setup and the scan, and uses a shorter
address allowance in the ports. This comparison needs no layout. -/
theorem direct_le (a : Args) (q : Request d r D c) (pc : ℕ) :
    TreeHead.stepBound a q + TreeHead.polynomial a q pc ≤
      TreeHead.Cached.stepBound a q + TreeHead.Cached.polynomial a q pc := by
  apply Nat.add_le_add
  · unfold TreeHead.stepBound TreeHead.Cached.stepBound TreeHead.Cached.restBound
    omega
  · apply Nat.add_le_add
    · exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)
    · apply TreeHead.fee_mono
      simp only [TreeHead.Cached.portBound, TreeHead.Cached.frontierBits]
      omega

theorem prepare_le {t : Batch} {u : Request t.d t.r D c}
    (s : ReaderSize u b) (x : SiteSize a pc b)
    (full : LinearIndependent ℚ u.A.col) (pos : 0 < u.Q) (mode : Bool) :
    prepareTime (t := t) mode a u pc ≤ prepareBound b := by
  have both := Nat.add_le_add (s.steps x full) (s.clock x full pos)
  cases mode
  · exact (direct_le a u pc).trans both
  · exact both

#print axioms portBound
#print axioms lineBound
#print axioms rowBound
#print axioms stepBound
#print axioms copyPrice
#print axioms wirePrice
#print axioms scanPrice
#print axioms portPrice
#print axioms clockBound
#print axioms prepareBound
#print axioms ReaderSize.frontier
#print axioms ReaderSize.ports
#print axioms ReaderSize.lines
#print axioms ReaderSize.rows
#print axioms ReaderSize.steps
#print axioms ReaderSize.copy
#print axioms ReaderSize.scan
#print axioms ReaderSize.clock
#print axioms direct_le
#print axioms prepare_le

end CVPRelease.HeadRate
