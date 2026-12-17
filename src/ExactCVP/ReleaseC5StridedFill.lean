import ExactCVP.ReleaseC5Traversal

/-! The matrix initializer uses this loop twice, once at stride one and once
at stride d+1. Unwritten cells of a dirty matrix are never read. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.StridedFill
open Algorithm Structured Kit

def ops : Ops := [.sub 73 73 74, .mul 75 73 71, .add 75 70 75, .store 75 72]
def code : Text := .whilePos 73 (block ops)
def cells (p stride n : ℕ) := (Finset.range n).image (fun i => p+i*stride)
def writes (p stride n : ℕ) : Finset ℕ := {ctl,73,75} ∪ cells p stride n

structure Header (m : Memory) (p stride : ℕ) (v : ℤ) : Prop where
  base : m 70 = p
  strideReg : m 71 = stride
  value : m 72 = v
  one : m 74 = 1

private theorem body {w : Window} {m : Memory} {p s i : ℕ} {v : ℤ}
    (h : Header m p s v) (n : m 73 = (i+1 : ℕ)) (above : 257 < p)
    (cap : p+i*s < w.hi) (cw : i+1 ≤ w.hi) (sw : s ≤ w.hi)
    (vw : bits v ≤ (w.env 0).width) :
    let u := evalBlock ops m
    Steps w (block ops) m u 4 ∧ SameOutside {73,75,p+i*s} m u ∧
      u 73 = i ∧ u (p+i*s) = v := by
  have pW : addressBits p ≤ (w.env 0).width := addressWidth (by omega)
  have sW : addressBits s ≤ (w.env 0).width := addressWidth sw
  have iW : addressBits i ≤ (w.env 0).width := addressWidth (by omega)
  have cW : bits ((i : ℤ)+1) ≤ (w.env 0).width := by simpa only [Nat.cast_add,Nat.cast_one] using addressWidth cw
  have prodW : bits ((i : ℤ)*s) ≤ (w.env 0).width := by
    simpa only [Nat.cast_mul] using (addressWidth (w := w) (x := i*s) (by omega))
  have sumW : bits ((p : ℤ)+i*s) ≤ (w.env 0).width := by
    simpa only [Nat.cast_add,Nat.cast_mul] using addressWidth cap.le
  have address : ((p : ℤ)+i*s).toNat = p+i*s := by rw [← Nat.cast_mul,← Nat.cast_add,Int.toNat_natCast]
  have oneW : bits (1 : ℤ) ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
  obtain ⟨rp,rs,rv,ro⟩ := h
  have safe : safeBlock w ops m := by
    simp [ops,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,operands,
      memoryAddresses,Finsupp.update_apply,n,rp,rs,rv,ro,address]
    omega
  have touched : writesIn {73,75,p+i*s} ops m := by
    simp [ops,writesIn,Named.Op.lower,bank,Op.writeAddress,Op.eval,Finsupp.update_apply,n,rp,rs,ro,address]
  refine ⟨Steps.block _ safe,evalBlock_frame touched,?_⟩
  simp (disch := omega) [ops,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ite_eq_right,
    n,rp,rs,rv,ro,address]

theorem run {w : Window} {m : Memory} (p s n : ℕ) (v : ℤ) (h : Header m p s v)
    (count : m 73 = n) (above : 257 < p) (reg : 256 < w.hi) (stride : 0 < s)
    (sw : s ≤ w.hi) (cw : n ≤ w.hi) (cap : ∀ i<n, p+i*s < w.hi)
    (vw : bits v ≤ (w.env 0).width) :
    ∃ u k, Steps w code m u k ∧ k ≤ 7*n+3 ∧ SameOutside (writes p s n) m u ∧
      ∀ i<n, u (p+i*s) = v := by
  let I (j : ℕ) (t : Memory) := j ≤ n ∧ t 73 = j ∧ Header t p s v ∧ ∀ i<n, j ≤ i → t (p+i*s)=v
  have stable {j t} (z : I j t) : I j (t.update ctl 1) := by
    obtain ⟨le,c,⟨rp,rs,rv,ro⟩,old⟩ := z
    refine ⟨le,?_,⟨?_,?_,?_,?_⟩,?_⟩
    all_goals try (solve | simpa [Finsupp.update_apply,show ctl=256 from rfl])
    intro i hi hj
    simpa (disch := omega) [Finsupp.update_apply,ite_eq_right,show ctl=256 from rfl] using old i hi hj
  have step {j t} (e : I (j+1) t) :
      ∃ u k, Steps w (block ops) t u k ∧ k ≤ 4 ∧ SameOutside (writes p s n) t u ∧ I j u := by
    obtain ⟨lim,c,head,old⟩ := e
    obtain ⟨runBody,kept,newCount,val⟩ := body head c above (cap j lim) (lim.trans cw) sw vw
    have addr : p+j*s ∈ cells p s n := Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr lim,rfl⟩
    have subset : ({73,75,p+j*s} : Finset ℕ) ⊆ writes p s n := by
      intro i hi; simp [writes] at *; rcases hi with rfl|rfl|rfl <;> simp_all
    have keep (i : ℕ) (h₁ : i ≠ 73) (h₂ : i ≠ 75) (h₃ : i ≠ p+j*s) :=
      kept i (by simp [h₁,h₂,h₃])
    refine ⟨_,_,runBody,le_rfl,kept.mono subset,by omega,newCount,
      ⟨(keep 70 (by decide) (by decide) (by omega)).trans head.base,
       (keep 71 (by decide) (by decide) (by omega)).trans head.strideReg,
       (keep 72 (by decide) (by decide) (by omega)).trans head.value,
       (keep 74 (by decide) (by decide) (by omega)).trans head.one⟩,?_⟩
    intro i hi lo
    rcases eq_or_lt_of_le lo with rfl|lt
    · exact val
    · have ne := Nat.mul_lt_mul_of_pos_right lt stride
      exact (keep _ (by omega) (by omega) (by omega)).trans (old i hi lt)
  obtain ⟨u,k,runLoop,charge,frame,last⟩ := countDown (counter := (73 : Fin 256)) I 4 reg
    (show ctl ∈ writes p s n by simp [writes]) (fun e => e.2.1)
    (fun e => e.2.1 ▸ addressWidth (e.1.trans cw)) stable step ⟨le_rfl,count,h,by omega⟩
  exact ⟨u,k,runLoop,charge,frame,fun i hi => last.2.2.2 i hi (Nat.zero_le _)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.StridedFill
