import ExactCVP.ReleaseC5ColumnPair
import LinftySVP.Layered.Proofs.C5.Arithmetic

/-! The full two-column matrix pass in C5.completion. Physical row order
is descending. Rows are disjoint and both old entries of a row are read
together, so this implements the simultaneous update in matrixView. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Columns
open Algorithm Structured Kit C5

def addr (p d i j : ℕ) := p+i*d+j
def Stored {d : ℕ} (m : Memory) (p : ℕ) (A : Change d) : Prop := ∀ i j,
  m (addr p d i.val j.val) = A i j

theorem addr_lt {p d : ℕ} (i j : Fin d) : addr p d i.val j.val < p+d*d := by
  have h := Nat.mul_le_mul_right d (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at h
  unfold addr
  omega

theorem addr_eq_iff {p d : ℕ} (i j k l : Fin d) :
    addr p d i.val j.val = addr p d k.val l.val ↔ i=k ∧ j=l := by
  constructor
  · intro e
    have pair : d*i.val+j.val = d*k.val+l.val := by
      simpa only [addr,Nat.add_assoc,Nat.mul_comm _ d,Nat.add_right_inj] using e
    have div := congrArg (· / d) pair
    have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
    simp only [Nat.mul_add_div hd,Nat.div_eq_of_lt j.isLt,Nat.div_eq_of_lt l.isLt,Nat.add_zero] at div
    rw [div] at pair
    exact ⟨Fin.ext div,Fin.ext (Nat.add_left_cancel pair)⟩
  · rintro ⟨rfl,rfl⟩; rfl

def mix {d} (A : Change d) (o j : Fin d) (a b u v : ℤ) : Change d := fun i k =>
  if k=o then A i o*a+A i j*b else if k=j then A i j*u-A i o*v else A i k

private def locate : Ops := [.sub 60 60 56, .mul 61 60 50, .add 61 52 61, .add 62 61 54]

def body : Text := .seq (block locate) (block ColumnPair.ops)
def code : Text := .whilePos 60 body
def writes (p d : ℕ) : Finset ℕ := insert ctl (Finset.Icc 60 67 ∪ Finset.Ico p (p+d*d))

structure Header (m : Memory) (p d j : ℕ) : Prop where
  stride : m 50 = d
  base : m 52 = p
  offset : m 54 = j
  one : m 56 = 1

private theorem addresses {w : Window} {m : Memory} {p d n : ℕ} (j : Fin d)
    (h : Header m p d j.val) (count : m 60 = (n+1 : ℕ)) (hn : n < d)
    (above : 257 < p) (room : p+d*d ≤ w.hi) :
    let z := evalBlock locate m
    Steps w (block locate) m z 4 ∧ SameOutside (Finset.Icc 60 62) m z ∧
      z 60 = n ∧ z 61 = (addr p d n 0 : ℤ) ∧ z 62 = (addr p d n j.val : ℤ) := by
  have dpos : 0 < d := by omega
  have dd := Nat.le_mul_of_pos_right d dpos
  have limit := addr_lt (p := p) (⟨n,hn⟩ : Fin d) j
  simp only [addr] at limit
  have natWidth {x : ℕ} (hx : x ≤ w.hi) : addressBits x ≤ (w.env 0).width := addressWidth hx
  have pW := natWidth (x := p) (by omega)
  have dW := natWidth (x := d) (by omega)
  have jW := natWidth (x := j.val) (by omega)
  have nW := natWidth (x := n) (by omega)
  have oW : 1 ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
  obtain ⟨rd,rp,rj,ro⟩ := h
  have countWord : bits ((n : ℤ)+1) ≤ (w.env 0).width := by
    simpa only [Nat.cast_add,Nat.cast_one] using (addressWidth (w := w) (x := n+1) (by omega))
  have productWord : bits ((n : ℤ)*d) ≤ (w.env 0).width := by
    simpa only [Nat.cast_mul] using (addressWidth (w := w) (x := n*d) (by omega))
  have firstWord : bits ((p : ℤ)+n*d) ≤ (w.env 0).width := by
    simpa only [Nat.cast_add,Nat.cast_mul] using (addressWidth (w := w) (x := p+n*d) (by omega))
  have safe : safeBlock w locate m := by
    simp [locate,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,operands,
      memoryAddresses,Finsupp.update_apply,count,ro,rd,rp,rj,show bits 1=1 from rfl]
    omega
  have touched : writesIn (Finset.Icc 60 62) locate m := by simp [locate,writesIn,Named.Op.lower,bank,Op.writeAddress]
  refine ⟨Steps.block _ safe,evalBlock_frame touched,?_⟩
  simp [locate,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,count,ro,rd,rp,rj,addr]

private structure Inv {d : ℕ} (w : Window) (A : Change d) (o j : Fin d) (p : ℕ)
    (a b u v : ℤ) (n : ℕ) (m : Memory) : Prop where
  bound : n ≤ d
  counter : m 60 = n
  header : Header m p d j.val
  factors : ColumnPair.Factors m a b u v
  entries : ∀ i k : Fin d, m (addr p d i.val k.val) =
    if i.val < n then A i k else mix A o j a b u v i k

private theorem stable {d w A o j p a b u v n m}
    (h : @Inv d w A o j p a b u v n m) (above : 257 < p) :
    Inv w A o j p a b u v n (m.update ctl 1) := by
  obtain ⟨bound,counter,⟨rd,rp,rj,one⟩,⟨aa,bb,uu,vv⟩,data⟩ := h
  refine ⟨bound,?_,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,?_⟩
  all_goals try (solve | simpa [Finsupp.update_apply,show ctl=256 from rfl])
  intro i k
  have sep : addr p d i.val k.val ≠ ctl := by unfold addr; change _ ≠ 256; omega
  simpa [Finsupp.update_apply,sep] using data i k

/-- Run the row loop with count d already loaded. It takes at most 17d+3
instructions. Only the bank scratch and the supplied matrix may change. -/
theorem run {w : Window} {m : Memory} {d p S F : ℕ} (A : Change d) (j : Fin d)
    (nj : 0 < j.val) (a b u v : ℤ) (h : Header m p d j.val) (count : m 60 = d)
    (f : ColumnPair.Factors m a b u v) (cf : ColumnPair.Bounded a b u v F)
    (data : Stored m p A) (hw : ∀ i k, bits (A i k) ≤ S) (above : 257 < p)
    (room : p+d*d ≤ w.hi) (word : S+F+1 ≤ (w.env 0).width) :
    let o : Fin d := ⟨0,by omega⟩
    ∃ z k, Steps w code m z k ∧ k ≤ 17*d+3 ∧ SameOutside (writes p d) m z ∧
      Stored z p (mix A o j a b u v) := by
  let o : Fin d := ⟨0,by omega⟩
  let I := Inv w A o j p a b u v
  have hd := Nat.le_mul_of_pos_right d (Nat.zero_lt_of_lt j.isLt)
  have reg : ctl < w.hi := by change 256 < _; omega
  have entry : I d m := ⟨le_rfl,count,h,f,fun i k => by simpa only [ite_eq_left i.isLt] using data i k⟩
  have runStep {n m'} (inv : I (n+1) m') :
      ∃ t k, Steps w body m' t k ∧ k ≤ 14 ∧ SameOutside (writes p d) m' t ∧ I n t := by
    let i : Fin d := ⟨n,inv.bound⟩
    let P := addr p d i.val o.val
    let Q := addr p d i.val j.val
    have head := inv.header
    obtain ⟨load,kept,cn,fp,fq⟩ := addresses j head inv.counter i.isLt above room
    let z := evalBlock locate m'
    have largeP : 257 < P := by dsimp [P,addr,o]; omega
    have largeQ : 257 < Q := by dsimp [Q,addr]; omega
    have endsP := addr_lt (p := p) i o
    have endsQ := addr_lt (p := p) i j
    have oj : o ≠ j := by intro e; have eq := congrArg Fin.val e; dsimp [o] at eq; omega
    have diff : P ≠ Q := fun e => oj ((addr_eq_iff ..).mp e).2
    have atCell (k : Fin d) : z (addr p d i.val k.val) = A i k := by
      have keep := kept (addr p d i.val k.val) (by simp [addr]; omega)
      exact keep.trans ((inv.entries i k).trans (ite_eq_left (Nat.lt_succ_self _)))
    have factors : ColumnPair.Factors z a b u v :=
      ⟨(kept 43 (by decide)).trans inv.factors.left,(kept 44 (by decide)).trans inv.factors.right,
       (kept 34 (by decide)).trans inv.factors.bezoutA,(kept 35 (by decide)).trans inv.factors.bezoutB⟩
    obtain ⟨step,pairKeep,first,second⟩ := ColumnPair.run fp fq (atCell o) (atCell j) factors
      largeP largeQ (endsP.trans_le room) (endsQ.trans_le room) diff (hw i o) (hw i j) cf word
    change SameOutside (ColumnPair.writes P Q) _ _ at pairKeep
    have all (k : ℕ) (hk : k ∉ Finset.Icc 60 62) (hpair : k ∉ ColumnPair.writes P Q) :=
      (pairKeep k hpair).trans (kept k hk)
    have broad : ColumnPair.writes P Q ⊆ writes p d := by
      intro k hk
      have pP : p ≤ P := by dsimp [P,addr]; omega
      have pQ : p ≤ Q := by dsimp [Q,addr]; omega
      change P < _ at endsP
      change Q < _ at endsQ
      simp [ColumnPair.writes,writes,show ctl=256 from rfl] at hk ⊢
      omega
    have regKeep : Finset.Icc 60 62 ⊆ writes p d := by
      intro k hk; simp [writes] at *; omega
    have small (k : ℕ) (hk : k < 60) : k ∉ ColumnPair.writes P Q := by simp [ColumnPair.writes]; omega
    have keptSmall (k : ℕ) (hk : k < 60) := all k (by simp; omega) (small k hk)
    refine ⟨_,14,load.seq step,le_rfl,(kept.mono regKeep).trans (pairKeep.mono broad),
      inv.bound.trans' (Nat.le_succ _),?_,?_,?_,?_⟩
    · exact (pairKeep 60 (by simp [ColumnPair.writes]; omega)).trans cn
    · exact ⟨(keptSmall 50 (by decide)).trans head.stride,(keptSmall 52 (by decide)).trans head.base,
        (keptSmall 54 (by decide)).trans head.offset,(keptSmall 56 (by decide)).trans head.one⟩
    · exact ⟨(keptSmall 43 (by decide)).trans inv.factors.left,(keptSmall 44 (by decide)).trans inv.factors.right,
        (keptSmall 34 (by decide)).trans inv.factors.bezoutA,(keptSmall 35 (by decide)).trans inv.factors.bezoutB⟩
    · intro row col
      by_cases hr : row=i
      · subst row
        simp only [i,Nat.lt_irrefl,ite_false]
        by_cases ho : col=o
        · subst col; simpa [mix] using first
        by_cases hj : col=j
        · subst col; simpa [mix,Ne.symm oj] using second
        have skipP : addr p d i.val col.val ≠ P := fun e => ho ((addr_eq_iff ..).mp e).2
        have skipQ : addr p d i.val col.val ≠ Q := fun e => hj ((addr_eq_iff ..).mp e).2
        have aboveRow : 257 < addr p d i.val col.val := by unfold addr; omega
        have keep := pairKeep (addr p d i.val col.val) (by simp [ColumnPair.writes,skipP,skipQ]; omega)
        simpa only [mix,ite_eq_right ho,ite_eq_right hj] using keep.trans (atCell col)
      · have skipP : addr p d row.val col.val ≠ P := fun e => hr ((addr_eq_iff ..).mp e).1
        have skipQ : addr p d row.val col.val ≠ Q := fun e => hr ((addr_eq_iff ..).mp e).1
        have aboveRow : 257 < addr p d row.val col.val := by unfold addr; omega
        have keep := all (addr p d row.val col.val) (by simp; omega)
          (by simp [ColumnPair.writes,skipP,skipQ]; omega)
        have neq : row.val ≠ n := fun e => hr (Fin.ext e)
        simpa only [show (row.val < n+1) = (row.val < n) by apply propext; omega] using keep.trans (inv.entries row col)
  obtain ⟨t,k,runLoop,charge,frame,post⟩ := countDown (w := w) (counter := (60 : Fin 256)) I 14 reg (Finset.mem_insert_self ..)
    (fun s => s.counter) (fun s => s.counter ▸ addressWidth (s.bound.trans (show d ≤ w.hi by omega)))
    (fun s => stable s above) runStep entry
  exact ⟨t,k,runLoop,charge,frame,fun i j => by simpa using post.entries i j⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.Columns
