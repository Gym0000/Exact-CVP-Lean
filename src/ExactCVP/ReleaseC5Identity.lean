import ExactCVP.ReleaseC5Columns
import ExactCVP.ReleaseC5StridedFill

/-! Materialization of the integer identity in a dirty row-major d-by-d
scratch matrix. The second pass writes exactly the diagonal. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Identity
open Algorithm Structured Kit C5
open Columns (addr Stored)

private def zeroSetup : Ops := [.const 74 1, .const 72 0, .add 70 52 72, .const 71 1, .mul 73 50 50]
private def diagonalSetup : Ops := [.add 73 50 72, .add 71 50 74, .const 72 1]
def code : Text := .seq (block zeroSetup) (.seq StridedFill.code (.seq (block diagonalSetup) StridedFill.code))
def writes (p d : ℕ) : Finset ℕ := insert ctl (Finset.Icc 70 75 ∪ Finset.Ico p (p+d*d))

private theorem subframe {p d s n : ℕ} (inside : ∀ i<n, p+i*s < p+d*d) :
    StridedFill.writes p s n ⊆ writes p d := by
  intro k hk
  simp only [StridedFill.writes,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
    StridedFill.cells,Finset.mem_image,Finset.mem_range] at hk
  simp only [writes,Finset.mem_insert,Finset.mem_union,Finset.mem_Icc,Finset.mem_Ico]
  rcases hk with (rfl|rfl|rfl)|⟨i,hi,rfl⟩
  · exact Or.inl rfl
  · omega
  · omega
  · have := inside i hi; omega

private theorem setup {w : Window} {m : Memory} {p d : ℕ} (rd : m 50 = d) (rp : m 52 = p)
    (above : 257 < p) (room : p+d*d ≤ w.hi) :
    let z := evalBlock zeroSetup m
    Steps w (block zeroSetup) m z 5 ∧ SameOutside (Finset.Icc 70 75) m z ∧
      StridedFill.Header z p 1 0 ∧ z 73 = (d*d : ℕ) := by
  have hd := Nat.le_mul_self d
  have pw : addressBits p ≤ (w.env 0).width := addressWidth (by omega)
  have dw : addressBits d ≤ (w.env 0).width := addressWidth (by omega)
  have ow : bits (1 : ℤ) ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
  have zw : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have safe : safeBlock w zeroSetup m := by
    simp [zeroSetup,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,rd,rp]
    omega
  have touched : writesIn (Finset.Icc 70 75) zeroSetup m := by simp [zeroSetup,writesIn,Named.Op.lower,bank,Op.writeAddress]
  refine ⟨Steps.block _ safe,evalBlock_frame touched,?_,?_⟩
  · constructor <;> simp [zeroSetup,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,rp]
  · simp [zeroSetup,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,rd]

private theorem prepareDiagonal {w : Window} {m : Memory} {p d : ℕ} (h : StridedFill.Header m p 1 0)
    (rd : m 50 = d) (above : 257 < p) (room : p+d*d ≤ w.hi) :
    let z := evalBlock diagonalSetup m
    Steps w (block diagonalSetup) m z 3 ∧ SameOutside (Finset.Icc 70 75) m z ∧
      StridedFill.Header z p (d+1) 1 ∧ z 73 = d := by
  obtain ⟨base,_,value,one⟩ := h
  have hd := Nat.le_mul_self d
  have dw : addressBits d ≤ (w.env 0).width := addressWidth (by omega)
  have ow : bits (1 : ℤ) ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
  have zw : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have safe : safeBlock w diagonalSetup m := by
    simp [diagonalSetup,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,rd,value,one]
    omega
  have touched : writesIn (Finset.Icc 70 75) diagonalSetup m := by
    simp [diagonalSetup,writesIn,Named.Op.lower,bank,Op.writeAddress]
  refine ⟨Steps.block _ safe,evalBlock_frame touched,?_,?_⟩
  · constructor <;> simp [diagonalSetup,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,base,rd,one]
  · simp [diagonalSetup,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,rd,value]

private theorem diagonalAddress {p d : ℕ} (i : Fin d) :
    addr p d i.val i.val = p+i.val*(d+1) := by unfold addr; ring

theorem run {w : Window} {m : Memory} (p d : ℕ) (rd : m 50 = d) (rp : m 52 = p)
    (above : 257 < p) (room : p+d*d ≤ w.hi) :
    ∃ z k, Steps w code m z k ∧ k ≤ 14+7*(d*d)+7*d ∧ SameOutside (writes p d) m z ∧
      Stored z p (1 : Change d) := by
  have hd := Nat.le_mul_self d
  have reg : 256 < w.hi := by omega
  have ow : bits (1 : ℤ) ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
  have flat {i} (hi : i<d*d) : p+i*1 < p+d*d := by simpa using hi
  have diag {i} (hi : i<d) : p+i*(d+1) < p+d*d := by
    simpa only [addr,Nat.mul_add,Nat.mul_one,Nat.add_assoc] using Columns.addr_lt (p := p) (⟨i,hi⟩ : Fin d) ⟨i,hi⟩
  obtain ⟨start,k0,head,count⟩ := setup rd rp above room
  obtain ⟨v,k₁,clear,ck,fc,zs⟩ := StridedFill.run p 1 (d*d) 0 head count above reg (by decide)
    (by omega) (by omega) (fun _ hi => (flat hi).trans_le room) (Nat.zero_le _)
  have fc' := fc.mono (subframe (fun _ hi => flat hi))
  have subset : Finset.Icc 70 75 ⊆ writes p d := by intro i hi; simp [writes,hi]
  have cleanData (i : ℕ) (lo : i < p) (outside : i ∉ ({ctl,73,75} : Finset ℕ)) :
      i ∉ StridedFill.writes p 1 (d*d) := by
    simp only [StridedFill.writes,Finset.mem_union,not_or,StridedFill.cells,Finset.mem_image]
    exact ⟨outside,by rintro ⟨j,_,eq⟩; omega⟩
  have still (i : ℕ) (hi : i < p) (hout : i ∉ ({ctl,73,75} : Finset ℕ)) :=
    fc i (cleanData i hi hout)
  have h' : StridedFill.Header v p 1 0 :=
    ⟨(still 70 (by omega) (by decide)).trans head.base,(still 71 (by omega) (by decide)).trans head.strideReg,
     (still 72 (by omega) (by decide)).trans head.value,(still 74 (by omega) (by decide)).trans head.one⟩
  have rv := (still 50 (by omega) (by decide)).trans ((k0 50 (by decide)).trans rd)
  obtain ⟨set,dk,header,size⟩ := prepareDiagonal (w := w) h' rv above room
  obtain ⟨z,k₂,diagonal,dc,fd,ones⟩ := StridedFill.run p (d+1) d 1 header size above reg (by omega)
    (by omega) (by omega) (fun _ hi => (diag hi).trans_le room) ow
  refine ⟨z,_,start.seq (clear.seq (set.seq diagonal)),by omega,
    (k0.mono subset).trans (fc'.trans ((dk.mono subset).trans (fd.mono (subframe (fun _ hi => diag hi))))),?_⟩
  intro i j
  by_cases e : i=j
  · subst j; simpa [diagonalAddress] using ones i.val i.isLt
  · have sq := Columns.addr_lt (p := p) i j
    have ij : i.val*d+j.val < d*d := by unfold addr at sq; omega
    have large : 257 < addr p d i.val j.val := by unfold addr; omega
    have untouched : addr p d i.val j.val ∉ StridedFill.cells p (d+1) d := by
      rintro hx
      obtain ⟨l,hl,hl'⟩ := Finset.mem_image.mp hx
      let t : Fin d := ⟨l,Finset.mem_range.mp hl⟩
      obtain ⟨ti,tj⟩ := (Columns.addr_eq_iff ..).mp ((diagonalAddress t).trans hl')
      exact e (ti.symm.trans tj)
    have keep := fd (addr p d i.val j.val) (by simp [StridedFill.writes,untouched,show ctl=256 from rfl]; omega)
    have mid := dk (addr p d i.val j.val) (by simp; omega)
    simpa [addr,Nat.add_assoc,Matrix.one_apply,e] using keep.trans (mid.trans
      (show v (addr p d i.val j.val) = 0 by simpa [addr,Nat.add_assoc] using zs _ ij))

end LinftySVP.Layered.Main.Impl.ReduceBasis.Identity
