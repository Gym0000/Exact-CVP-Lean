import LinftySVP.Layered.Impl.ReduceBasis.Bezout
import ExactCVP.ReleaseC5Columns

/-! One nonzero elimination in the completion fold. The machine first
computes the signed Bézout tuple, then uses those same three registers
to update the two physical columns. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.CompletionStep
open Algorithm Structured Kit C5
open Columns (Stored mix)

private def prepare : Ops := [.ediv 43 20 33, .ediv 44 21 33, .sub 60 50 50, .add 20 33 60, .add 60 50 60]
def code : Text := .seq Bezout.code (.seq (block prepare) Columns.code)
def writes (p d : ℕ) := Bezout.writes ∪ ({20,43,44,60} ∪ Columns.writes p d)

private theorem preparePath {w : Window} {m : Memory} {d K : ℕ} {a b g u v : ℤ}
    (ar : m 20=a) (br : m 21=b) (gr : m 33=g) (ur : m 34=u) (vr : m 35=v) (dr : m 50=d)
    (ha : a.natAbs ≤ K) (hb : b.natAbs ≤ K) (hg : g.natAbs ≤ K)
    (room : 256 < w.hi) (dw : d ≤ w.hi) (word : K.size ≤ (w.env 0).width) :
    let z := evalBlock prepare m
    Steps w (block prepare) m z 5 ∧ SameOutside {20,43,44,60} m z ∧
      ColumnPair.Factors z (a/g) (b/g) u v ∧ z 60=d ∧ z 20=g := by
  have aw : bits a ≤ (w.env 0).width := (Nat.size_le_size ha).trans word
  have bw : bits b ≤ (w.env 0).width := (Nat.size_le_size hb).trans word
  have gw : bits g ≤ (w.env 0).width := (Nat.size_le_size hg).trans word
  have wd : addressBits d ≤ (w.env 0).width := addressWidth dw
  have zw : bits (0:ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have safe : safeBlock w prepare m := by
    simp [prepare,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,
      operands,Finsupp.update_apply,ar,br,gr,dr]; omega
  have touched : writesIn {20,43,44,60} prepare m := by simp [prepare,writesIn,Op.writeAddress,Named.Op.lower,bank]
  refine ⟨Steps.block _ safe,evalBlock_frame touched,?_,?_,?_⟩
  · constructor <;> simp [prepare,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ar,br,gr,dr,ur,vr]
  all_goals simp [prepare,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,dr,gr]

theorem run {w : Window} {m : Memory} {d p K S : ℕ} (j : Fin d) (nj : 0<j.val)
    (A : Change d) (a b : ℤ) (ha : a.natAbs ≤ K) (hb : b.natAbs ≤ K) (one : 1 ≤ K) (nonzero : b ≠ 0)
    (ar : m 20=a) (br : m 21=b) (h : Columns.Header m p d j.val)
    (rep : Stored m p A) (size : ∀ i l, bits (A i l) ≤ S)
    (above : 257 < p) (room : p+d*d ≤ w.hi) (word : S+K.size+1 ≤ (w.env 0).width) :
    let o : Fin d := ⟨0,by omega⟩
    let g := (Int.gcd a b : ℤ)
    let W := mix A o j (a/g) (b/g) (Int.gcdA a b) (Int.gcdB a b)
    ∃ t k, Steps w code m t k ∧ k ≤ 30+30*K.size+17*d ∧ SameOutside (writes p d) m t ∧
      t 20=g ∧ g.natAbs ≤ K ∧ Stored t p W ∧ ∀ i l, bits (W i l) ≤ S+K.size+1 := by
  let o : Fin d := ⟨0,by omega⟩
  let g := (Int.gcd a b : ℤ)
  have gg : g.natAbs ≤ K := (Nat.gcd_le_right _ (Int.natAbs_pos.mpr nonzero)).trans hb
  have dw := Nat.le_mul_self d
  have reg : 256 < w.hi := by omega
  have wide : K.size ≤ (w.env 0).width := by omega
  obtain ⟨z,k,bz,bc,mz,gcd,uu,vv,ub,vb⟩ := Bezout.run a b K ar br ha hb one reg wide
  obtain ⟨setup,mp,coeff,count,result⟩ := preparePath (w := w) ((mz 20 (by decide)).trans ar)
    ((mz 21 (by decide)).trans br) gcd uu vv ((mz 50 (by decide)).trans h.stride) ha hb gg reg (by omega) wide
  have preserved (i : ℕ) (hbz : i ∉ Bezout.writes) (hprep : i ∉ ({20,43,44,60} : Finset ℕ)) :=
    (mp i hprep).trans (mz i hbz)
  have header : Columns.Header (evalBlock prepare z) p d j.val := ⟨
    (preserved 50 (by decide) (by decide)).trans h.stride,(preserved 52 (by decide) (by decide)).trans h.base,
    (preserved 54 (by decide) (by decide)).trans h.offset,(preserved 56 (by decide) (by decide)).trans h.one⟩
  have matrix : Stored (evalBlock prepare z) p A := by
    intro i l
    let q := Columns.addr p d i.val l.val
    have large : 257<q := by dsimp [q,Columns.addr]; omega
    exact (preserved q (by simp [Bezout.writes,show ctl=256 from rfl]; omega) (by simp; omega)).trans (rep i l)
  have cf : ColumnPair.Bounded (a/g) (b/g) (Int.gcdA a b) (Int.gcdB a b) K.size := ⟨
    Nat.size_le_size ((Int.natAbs_ediv_le_natAbs _ _).trans ha),Nat.size_le_size ((Int.natAbs_ediv_le_natAbs _ _).trans hb),
    Nat.size_le_size (uu ▸ ub),Nat.size_le_size (vv ▸ vb)⟩
  obtain ⟨t,k₁,rows,rc,keep,stored⟩ := Columns.run A j nj _ _ _ _ header count coeff cf matrix size above room word
  have akw := Nat.size_le_size ha
  have allKeep := mz.union_trans (mp.union_trans keep)
  refine ⟨t,_,bz.seq (setup.seq rows),by omega,allKeep,(keep 20 (by simp [Columns.writes,show ctl=256 from rfl]; omega)).trans result,
    gg,stored,?_⟩
  intro i l
  obtain ⟨first,second⟩ := ColumnPair.valueBounds (size i o) (size i j) cf
  unfold mix
  split
  · exact first
  split
  · exact second
  · exact (size i l).trans (by omega)

end LinftySVP.Layered.Main.Impl.ReduceBasis.CompletionStep
