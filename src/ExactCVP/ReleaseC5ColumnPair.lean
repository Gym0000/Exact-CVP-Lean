import ExactCVP.ReleaseC5Traversal

/-! Simultaneous inverse Bézout update of two cells of one integer matrix
row. Both old entries are loaded before either is replaced. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ColumnPair
open Algorithm Structured Kit

/-- Registers 43 and 44 contain a/g and b/g, while 34 and 35 contain
the exact gcdA and gcdB produced by the extended gcd procedure. -/
structure Factors (m : Memory) (a b u v : ℤ) : Prop where
  left : m 43 = a
  right : m 44 = b
  bezoutA : m 34 = u
  bezoutB : m 35 = v

structure Bounded (a b u v : ℤ) (F : ℕ) : Prop where
  left : bits a ≤ F
  right : bits b ≤ F
  bezoutA : bits u ≤ F
  bezoutB : bits v ≤ F

def ops : Ops := [.load 63 61, .load 64 62, .mul 65 63 43, .mul 66 64 44,
  .add 65 65 66, .mul 66 64 34, .mul 67 63 35, .sub 66 66 67, .store 61 65, .store 62 66]

def writes (p q : ℕ) : Finset ℕ := Finset.Icc 63 67 ∪ {p,q}

theorem valueBounds {x y a b u v : ℤ} {S F : ℕ} (hx : bits x ≤ S) (hy : bits y ≤ S)
    (h : Bounded a b u v F) :
    bits (x*a+y*b) ≤ S+F+1 ∧ bits (y*u-x*v) ≤ S+F+1 := by
  obtain ⟨ha,hb,hu,hv⟩ := h
  have xa := Random.bits_mul_le x a
  have yb := Random.bits_mul_le y b
  have yu := Random.bits_mul_le y u
  have xv := Random.bits_mul_le x v
  exact ⟨Random.bits_add_le _ _ (by omega) (by omega),Random.bits_sub_le _ _ (by omega) (by omega)⟩

theorem run {w : Window} {m : Memory} {p q S F : ℕ} {x y a b u v : ℤ}
    (ip : m 61 = p) (iq : m 62 = q) (xp : m p = x) (yq : m q = y) (h : Factors m a b u v)
    (aboveP : 257 < p) (aboveQ : 257 < q) (pd : p < w.hi) (qd : q < w.hi) (diff : p ≠ q)
    (hx : bits x ≤ S) (hy : bits y ≤ S) (cf : Bounded a b u v F)
    (word : S+F+1 ≤ (w.env 0).width) :
    let z := evalBlock ops m
    Steps w (block ops) m z 10 ∧ SameOutside (writes p q) m z ∧
      z p = x*a+y*b ∧ z q = y*u-x*v := by
  have av : addressBits p ≤ (w.env 0).width := addressWidth pd.le
  have bv : addressBits q ≤ (w.env 0).width := addressWidth qd.le
  obtain ⟨sum,dif⟩ := valueBounds hx hy cf
  obtain ⟨ha,hb,hu,hv⟩ := cf
  obtain ⟨ra,rb,ru,rv⟩ := h
  have xa := Random.bits_mul_le x a
  have yb := Random.bits_mul_le y b
  have yu := Random.bits_mul_le y u
  have xv := Random.bits_mul_le x v
  have safe : safeBlock w ops m := by
    simp (disch := omega) [ops,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      operands,memoryAddresses,Finsupp.update_apply,ite_eq_right,ip,iq,ra,rb,ru,rv,xp,yq]
    omega
  have touched : writesIn (writes p q) ops m := by
    simp (disch := omega) [ops,writes,writesIn,Named.Op.lower,bank,Op.writeAddress,
      Op.eval,Finsupp.update_apply,ite_eq_right,ip,iq]
  refine ⟨Steps.block _ safe,evalBlock_frame touched,?_⟩
  simp (disch := omega) [ops,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
    ite_eq_right,ip,iq,ra,rb,ru,rv,xp,yq]

end LinftySVP.Layered.Main.Impl.ReduceBasis.ColumnPair
