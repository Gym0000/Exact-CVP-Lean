import ExactCVP.ReleaseC5CompletionLayout

/-! Materialize the diagonal sign and the initial gcd at a positive rank. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Completion
open Algorithm Structured Kit C5

private def readHead : Ops := [.load 21 51, .const 57 0, .sub 58 57 21]
private def commitHead : Ops := [.store 52 59, .mul 20 21 59, .const 54 1, .const 56 1, .sub 55 50 56]
def start : Text := .seq Identity.code (.seq (block readHead) (.seq (Bezout.signCode 58 59) (block commitHead)))

private theorem readPath {w d} (l : Layout w d) (z : Coeff d) (hd : 0<d) {m : Memory}
    (port : Ports l z m) (word : bits (z ⟨0,hd⟩) ≤ (w.env 0).width) :
    let t := evalBlock readHead m
    Steps w (block readHead) m t 3 ∧ SameOutside {21,57,58} m t ∧
      t 21 = z ⟨0,hd⟩ ∧ t 58 = -z ⟨0,hd⟩ := by
  have above := l.above; have sep := l.separate; have room := l.room
  have vp : addressBits l.vec ≤ (w.env 0).width := addressWidth (by omega)
  have val : m l.vec = z ⟨0,hd⟩ := by simpa using port.entry ⟨0,hd⟩
  have zw : bits (0:ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have safe : safeBlock w readHead m := by
    simp [readHead,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,operands,
      memoryAddresses,Finsupp.update_apply,port.vector,val]; omega
  have touched : writesIn {21,57,58} readHead m := by simp [readHead,writesIn,Op.writeAddress,Named.Op.lower,bank]
  refine ⟨Steps.block _ safe,evalBlock_frame touched,?_⟩
  simp [readHead,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,port.vector,val]

private theorem commitPath {w d} (l : Layout w d) {m : Memory} {x : ℤ} (hd : 0<d)
    (mVal : m 21=x) (sign : m 59=Bezout.polarity x) (rank : m 50=d) (base : m 52=l.mat)
    (word : bits x ≤ (w.env 0).width) :
    let t := evalBlock commitHead m
    Steps w (block commitHead) m t 5 ∧ SameOutside ({20,54,55,56,l.mat} : Finset ℕ) m t ∧
      t l.mat = Bezout.polarity x ∧ t 20=(x.natAbs : ℤ) ∧ t 54=1 ∧ t 55=(d-1 : ℕ) ∧ t 56=1 := by
  have above := l.matrixAbove; have cap := l.room
  have size := Nat.le_mul_self d
  have aw : addressBits l.mat ≤ (w.env 0).width := addressWidth (by omega)
  have dw : addressBits d ≤ (w.env 0).width := addressWidth (by omega)
  have ow : 1 ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
  have safe : safeBlock w commitHead m := by
    simp (disch := omega) [commitHead,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      operands,memoryAddresses,Finsupp.update_apply,ite_eq_right,rank,base,mVal,sign,
      Bezout.polarity_width,show bits 1=1 from rfl]; omega
  have touched : writesIn {20,54,55,56,l.mat} commitHead m := by simp [commitHead,writesIn,Op.writeAddress,Named.Op.lower,bank,base]
  refine ⟨Steps.block _ safe,evalBlock_frame touched,?_⟩
  simp (disch := omega) [commitHead,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
    ite_eq_right,mVal,sign,rank,base,Bezout.magnitude,Nat.cast_sub (show 1 ≤ d by omega)]

theorem start_run {w d} (l : Layout w d) (z : Coeff d) (K : ℕ) (hd : 0<d)
    {m : Memory} (port : Ports l z m) (bound : ∀ i, (z i).natAbs ≤ K)
    (word : K.size ≤ (w.env 0).width) :
    ∃ t k, Steps w start m t k ∧ k ≤ 26+7*(d*d)+7*d ∧ SameOutside (writes l.mat d) m t ∧
      Cursor l z ⟨0,hd⟩ K 1 t := by
  let o : Fin d := ⟨0,hd⟩
  let p := l.mat
  have above := l.matrixAbove
  have cap := l.room
  have sq := Nat.le_mul_self d
  have writable : p < p+d*d := by dsimp [p]; omega
  have room : ctl < w.hi := by change 256 < _; omega
  have width : bits (z o) ≤ (w.env 0).width := (Nat.size_le_size (bound o)).trans word
  obtain ⟨v,k₀,ident,ic,fi,matrix⟩ := Identity.run (w := w) p d port.rank port.matrix above cap
  have idSet : Identity.writes p d ⊆ writes p d := by intro i hi; simp [Identity.writes,writes] at *; omega
  have vPort := port.keep (fi.mono idSet)
  obtain ⟨read,fr,val,test⟩ := readPath l z hd vPort width
  obtain ⟨s,k₁,sign,sc,fs,signedVal⟩ := Bezout.signPath 58 59 w _ (z o) test room width
    (addressWidth (show 1 ≤ w.hi by omega))
  have rfs (i : ℕ) (no1 : i ∉ ({21,57,58} : Finset ℕ)) (no2 : i ∉ ({ctl,59} : Finset ℕ)) :=
    (fs i no2).trans (fr i no1)
  obtain ⟨commit,fc,first,g,idx,rem,one⟩ := commitPath l hd ((fs 21 (by decide)).trans val) signedVal
    ((rfs 50 (by decide) (by decide)).trans vPort.rank) ((rfs 52 (by decide) (by decide)).trans vPort.matrix) width
  have same := (fi.mono idSet).trans ((fr.mono (show {21,57,58} ⊆ writes p d by
    intro i hi; simp [writes] at *; omega)).trans ((fs.mono (show {ctl,59} ⊆ writes p d by
    intro i hi; simp [writes] at *; omega)).trans (fc.mono (show {20,54,55,56,p} ⊆ writes p d by
    intro i hi; simp [writes] at *; omega))))
  refine ⟨_,_,ident.seq (read.seq (sign.seq commit)),by omega,same,port.keep same,idx,rem,one,?_,?_,?_,?_⟩
  · simpa only [stage_first,initial] using g
  · rw [g,Int.natAbs_natCast]; exact bound o
  · rw [stage_first]
    intro i j
    change _ = if i=o ∧ j=o then Bezout.polarity (z o) else if i=j then 1 else 0
    by_cases atFirst : i=o ∧ j=o
    · obtain ⟨rfl,rfl⟩ := atFirst
      simpa [o,Columns.addr] using first
    · let q := Columns.addr p d i.val j.val
      have large : 257 < q := by dsimp [q,Columns.addr,p]; omega
      have off : q ≠ p := by
        intro eq
        have pair : Columns.addr p d i.val j.val = Columns.addr p d o.val o.val := by simpa [q,o,Columns.addr] using eq
        exact atFirst ((Columns.addr_eq_iff ..).mp pair)
      have keep := (fc q (by change q ∉ ({20,54,55,56,p} : Finset ℕ); simp [off]; omega)).trans
        (rfs q (by simp; omega) (by simp [show ctl=256 from rfl]; omega))
      simpa only [ite_eq_right atFirst,Matrix.one_apply] using keep.trans (matrix i j)
  · intro i j
    rw [stage_first]
    simp only [initial, rowWidth]
    split <;> split <;> first | exact (by decide : bits 1 ≤ 1).trans (by omega)
                              | exact Nat.zero_le _

end LinftySVP.Layered.Main.Impl.ReduceBasis.Completion
