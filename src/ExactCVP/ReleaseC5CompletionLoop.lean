import ExactCVP.ReleaseC5CompletionStart

/-! Positive-rank completion scans the coefficient vector from left to
right; a zero entry skips the entire Bézout and two-column operation. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Completion
open Algorithm Structured Kit C5

private def probe : Ops := [.add 59 51 54, .load 21 59, .mul 58 21 21]
private def advance : Ops := [.add 54 54 56, .sub 55 55 56]
private def act : Text := .ifPos 58 CompletionStep.code .skip
def body : Text := .seq (block probe) (.seq act (block advance))
def loopCode : Text := .whilePos 55 body

private theorem probePath {w d} (l : Layout w d) (z : Coeff d) (j : Fin d) {m : Memory}
    (port : Ports l z m) (index : m 54=j.val) (valueWidth : bits (z j) ≤ (w.env 0).width) :
    let t := evalBlock probe m
    Steps w (block probe) m t 3 ∧ SameOutside {21,58,59} m t ∧
      t 21=z j ∧ t 58=z j*z j := by
  have above := l.above; have sep := l.separate; have room := l.room
  have addr : ((l.vec : ℤ)+j.val).toNat = l.vec+j.val := by rw [← Nat.cast_add,Int.toNat_natCast]
  have bv : addressBits l.vec ≤ (w.env 0).width := addressWidth (by omega)
  have ix : addressBits j.val ≤ (w.env 0).width := addressWidth (by omega)
  have pv : bits ((l.vec : ℤ)+j.val) ≤ (w.env 0).width := by
    simpa only [Nat.cast_add] using (addressWidth (w := w) (x := l.vec+j.val) (by omega))
  have safe : safeBlock w probe m := by
    simp (disch := omega) [probe,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,operands,
      memoryAddresses,Finsupp.update_apply,ite_eq_right,port.vector,index,addr,port.entry j]; omega
  have touched : writesIn {21,58,59} probe m := by simp [probe,writesIn,Op.writeAddress,Named.Op.lower,bank]
  refine ⟨Steps.block _ safe,evalBlock_frame touched,?_⟩
  simp (disch := omega) [probe,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ite_eq_right,
    port.vector,index,addr,port.entry j]

private theorem advancePath {w : Window} {d j : ℕ} {m : Memory} (index : m 54=j)
    (remain : m 55=(d-j : ℕ)) (one : m 56=1) (hj : j<d) (wd : d ≤ w.hi) (room : 256 < w.hi) :
    let t := evalBlock advance m
    Steps w (block advance) m t 2 ∧ SameOutside {54,55} m t ∧
      t 54=(j+1 : ℕ) ∧ t 55=(d-(j+1) : ℕ) := by
  have jw : addressBits j ≤ (w.env 0).width := addressWidth (hj.le.trans wd)
  have rwid : addressBits (d-j) ≤ (w.env 0).width := addressWidth ((Nat.sub_le ..).trans wd)
  have ow : bits (1:ℤ) ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
  have safe : safeBlock w advance m := by
    simp [advance,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,operands,
      memoryAddresses,Finsupp.update_apply,index,remain,one]; omega
  have touched : writesIn {54,55} advance m := by simp [advance,writesIn,Op.writeAddress,Named.Op.lower,bank]
  refine ⟨Steps.block _ safe,evalBlock_frame touched,?_⟩
  simp [advance,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,index,remain,one]; omega

private theorem selectPath {w d} (l : Layout w d) (z : Coeff d) (hd : 0<d) (j : Fin d) (pos : 0<j.val)
    (s : ℤ × Change d) (S K : ℕ) {m : Memory} (header : Columns.Header m l.mat d j.val)
    (ar : m 20=s.1) (br : m 21=z j) (test : m 58=z j*z j)
    (ha : s.1.natAbs ≤ K) (hb : (z j).natAbs ≤ K) (one : 1≤K)
    (stored : Columns.Stored m l.mat s.2) (size : ∀ i k, bits (s.2 i k) ≤ S)
    (width : S+K.size+1 ≤ (w.env 0).width) (square : 2*K.size ≤ (w.env 0).width) :
    let r := next z ⟨0,hd⟩ s j
    ∃ t k, Steps w act m t k ∧ k ≤ 31+30*K.size+17*d ∧ SameOutside (CompletionStep.writes l.mat d) m t ∧
      t 20=r.1 ∧ (t 20).natAbs ≤ K ∧ Columns.Stored t l.mat r.2 ∧
      ∀ i c, bits (r.2 i c) ≤ S+K.size+1 := by
  let o : Fin d := ⟨0,hd⟩
  have ne : j ≠ o := fun eq => (Nat.ne_of_gt pos) (congrArg Fin.val eq)
  have bw : bits (z j) ≤ K.size := Nat.size_le_size hb
  have sw := Random.bits_mul_le (z j) (z j)
  have guardWidth : bits (m 58) ≤ (w.env 0).width := test ▸ (sw.trans (by omega))
  have above := l.matrixAbove; have space := l.room
  have reg : ctl < w.hi := by change 256 < _; omega
  by_cases zero : z j=0
  · have off : ¬0 < m 58 := by simp [test,zero]
    have keep : SameOutside (CompletionStep.writes l.mat d) m (m.update ctl 1) :=
      (SameOutside.refl _ _).update (by simp [CompletionStep.writes,Bezout.writes]) 1
    refine ⟨_,_,Steps.ifFalse off reg guardWidth (Steps.skip w m),by omega,keep,?_⟩
    simp only [next,zero,or_true,ite_true,show ctl=256 from rfl,Finsupp.update_apply]
    refine ⟨by simpa using ar,by simpa [ar] using ha,?_,fun i c => (size i c).trans (by omega)⟩
    intro i c
    have large : 257 < Columns.addr l.mat d i.val c.val := by unfold Columns.addr; omega
    simpa (disch := omega) [show ctl=256 from rfl,Finsupp.update_apply,ite_eq_right] using stored i c
  · have on : 0 < m 58 := test ▸ (by simpa [pow_two] using sq_pos_of_ne_zero zero)
    obtain ⟨t,k,step,charge,keep,g,gb,rep,widths⟩ := CompletionStep.run j pos s.2 s.1 (z j) ha hb one zero
      ar br header stored size above space width
    refine ⟨t,_,Steps.ifTrue on reg guardWidth step,by omega,keep,?_⟩
    simpa only [next,show ¬(j=⟨0,hd⟩ ∨ z j=0) from not_or.mpr ⟨ne,zero⟩,ite_false]
      using And.intro g (And.intro (g ▸ gb) (And.intro rep widths))

private theorem step_run {w d} (l : Layout w d) (z : Coeff d) (hd : 0<d) (K : ℕ)
    (bound : ∀ t, (z t).natAbs ≤ K) (one : 1≤K) (wide : requiredWidth d K ≤ (w.env 0).width)
    (j : Fin d) (pos : 0<j.val) {m : Memory} (cursor : Cursor l z ⟨0,hd⟩ K j.val m) :
    ∃ t k, Steps w body m t k ∧ k ≤ 36+30*K.size+17*d ∧ SameOutside (writes l.mat d) m t ∧
      Cursor l z ⟨0,hd⟩ K (j.val+1) t := by
  let o : Fin d := ⟨0,hd⟩
  have room := l.room; have above := l.matrixAbove; have dsq := Nat.le_mul_self d
  have cap : rowWidth j.val K+K.size+1 ≤ (w.env 0).width := (rowWidth_succ .. ▸ rowWidth_le j.isLt).trans wide
  have kw : K.size ≤ (w.env 0).width := by omega
  have square : 2*K.size ≤ (w.env 0).width := by unfold requiredWidth at wide; omega
  obtain ⟨probeRun,fp,val,test⟩ := probePath l z j cursor.ports cursor.index ((Nat.size_le_size (bound j)).trans kw)
  have ahead (i : ℕ) (hout : i ∉ ({21,58,59} : Finset ℕ)) := fp i hout
  have header : Columns.Header (evalBlock probe m) l.mat d j.val :=
    ⟨(ahead 50 (by decide)).trans cursor.ports.rank,(ahead 52 (by decide)).trans cursor.ports.matrix,
      (ahead 54 (by decide)).trans cursor.index,(ahead 56 (by decide)).trans cursor.one⟩
  have stored : Columns.Stored (evalBlock probe m) l.mat (stage z o j.val).2 := by
    intro i k
    exact (fp _ (by simp [Columns.addr]; omega)).trans (cursor.stored i k)
  obtain ⟨v,k,sel,cost,fs,g,gb,data,size⟩ := selectPath l z hd j pos (stage z o j.val) _ K header
    ((ahead 20 (by decide)).trans cursor.gcd) val test (cursor.gcd ▸ cursor.bound) (bound j) one stored cursor.size cap square
  have safeReg (i : ℕ) (lo : 54 ≤ i) (hi : i ≤ 56) : i ∉ CompletionStep.writes l.mat d := by
    simp [CompletionStep.writes,Bezout.writes,Columns.writes,show ctl=256 from rfl]; omega
  have keep (i : ℕ) (lo : 54 ≤ i) (hi : i ≤ 56) := (fs i (safeReg i lo hi)).trans (fp i (by simp; omega))
  obtain ⟨inc,fi,idx,rem⟩ := advancePath (w := w) ((keep 54 (by decide) (by decide)).trans cursor.index)
    ((keep 55 (by decide) (by decide)).trans cursor.left) ((keep 56 (by decide) (by decide)).trans cursor.one)
    j.isLt (by omega) (by omega)
  have selected : CompletionStep.writes l.mat d ⊆ writes l.mat d := by
    intro i hi; simp [CompletionStep.writes,Bezout.writes,Columns.writes,writes] at *; omega
  have allSame := (fp.mono (show {21,58,59} ⊆ writes l.mat d by intro i hi; simp [writes] at *; omega)).trans
    ((fs.mono selected).trans (fi.mono (show {54,55} ⊆ writes l.mat d by intro i hi; simp [writes] at *; omega)))
  refine ⟨_,_,probeRun.seq (sel.seq inc),by omega,allSame,cursor.ports.keep allSame,idx,rem,
    (fi 56 (by decide)).trans ((keep 56 (by decide) (by decide)).trans cursor.one),?_,?_,?_,?_⟩
  · rw [stage_succ]; exact (fi 20 (by decide)).trans g
  · rwa [fi 20 (by decide)]
  · rw [stage_succ]
    intro i c; exact (fi _ (by simp [Columns.addr]; omega)).trans (data i c)
  · rw [stage_succ,← rowWidth_succ]; exact size

private theorem stable {w d l z o K j m} (c : @Cursor w d l z o K j m) : Cursor l z o K j (m.update ctl 1) := by
  have above := l.matrixAbove
  have same := (SameOutside.refl (writes l.mat d) m).update (show ctl ∈ writes l.mat d by simp [writes]) 1
  refine ⟨c.ports.keep same,?_,?_,?_,?_,?_,?_,c.size⟩
  all_goals try (solve | simpa [Finsupp.update_apply,show ctl=256 from rfl] using c.index
                       | simpa [Finsupp.update_apply,show ctl=256 from rfl] using c.left
                       | simpa [Finsupp.update_apply,show ctl=256 from rfl] using c.one
                       | simpa [Finsupp.update_apply,show ctl=256 from rfl] using c.gcd
                       | simpa [Finsupp.update_apply,show ctl=256 from rfl] using c.bound)
  intro i k
  simpa (disch := omega) [Columns.addr,Finsupp.update_apply,show ctl=256 from rfl,ite_eq_right] using c.stored i k

theorem loop_run {w d} (l : Layout w d) (z : Coeff d) (hd : 0<d) (K : ℕ) (one : 1≤K)
    (bound : ∀ t, (z t).natAbs ≤ K) (wide : requiredWidth d K ≤ (w.env 0).width)
    {m : Memory} (head : Cursor l z ⟨0,hd⟩ K 1 m) :
    ∃ t k, Steps w loopCode m t k ∧ k ≤ (39+30*K.size+17*d)*(d-1)+3 ∧ SameOutside (writes l.mat d) m t ∧
      Columns.Stored t l.mat (C5.completion z) := by
  let I (n : ℕ) (v : Memory) := ∃ j, 1≤j ∧ j+n=d ∧ Cursor l z ⟨0,hd⟩ K j v
  have entry : I (d-1) m := ⟨1,le_rfl,by omega,head⟩
  have counter {n v} (e : I n v) : v 55=n := by obtain ⟨j,_,eq,c⟩ := e; rw [c.left]; omega
  have cap := l.room; have above := l.matrixAbove; have dsq := Nat.le_mul_self d
  have reg : ctl < w.hi := by change 256 < _; omega
  have width {n v} (e : I n v) : bits (v 55) ≤ (w.env 0).width := by
    rw [counter e]; obtain ⟨j,_,eq,_⟩ := e; exact addressWidth (by omega)
  have preserve {n v} (e : I n v) : I n (v.update ctl 1) := by
    obtain ⟨j,pos,eq,c⟩ := e; exact ⟨j,pos,eq,stable c⟩
  have iter {n v} (e : I (n+1) v) :
      ∃ t k, Steps w body v t k ∧ k ≤ 36+30*K.size+17*d ∧ SameOutside (writes l.mat d) v t ∧ I n t := by
    obtain ⟨j,pos,eq,c⟩ := e
    obtain ⟨t,k,step,cost,same,nextState⟩ := step_run l z hd K bound one wide ⟨j,by omega⟩ pos c
    exact ⟨t,k,step,cost,same,j+1,by omega,by omega,nextState⟩
  obtain ⟨t,k,step,cost,same,j,_,eq,last⟩ := countDown (counter := (55 : Fin 256)) I _ reg
    (show ctl ∈ writes l.mat d by simp [writes]) counter width preserve iter entry
  have e : j=d := by omega
  subst j
  refine ⟨t,k,step,?_,same,?_⟩
  · rwa [show 39+30*K.size+17*d = 36+30*K.size+17*d+3 by omega]
  · rw [← stage_last z hd]; exact last.stored

end LinftySVP.Layered.Main.Impl.ReduceBasis.Completion
