import ExactCVP.ReleaseChartPackPower

/-! # A descending diagonal scan with one store per index -/

namespace CVPRelease.ChartPack

open LinftySVP.Algorithm (Memory bits addressBits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LevelReuse (Cache)
open Edge (ExactRun)

variable {d r c : ℕ} {a : Plan d r c} {C : Cache (15*d+r)} {W : Window}
    {s u : Memory}

open ShearMatrixRAM (flag flagOps scaleOps flag_bits diag_eq)
open LinftySVP.Algorithm (bits_mul_bound bits_sub_bound)

def downOps : Ops := [.sub r[30] r[30] r[22]]
def storeOps : Ops := [.add r[32] r[202] r[30], .store r[32] r[33]]
def diagBody : Text := .seq (block downOps) (.seq (block flagOps)
  (.seq (block scaleOps) (block storeOps)))
def diagText : Text := .seq powerText (.whilePos r[30] diagBody)
def diagTicks (a : Plan d r c) := powerTicks a+(c*(12+3)+3)
def diagArea (a : Plan d r c) := scratch ∪ rg a.delta c
def cell (ptr : ℕ) := insert ptr (rg 30 6)

structure Fixed (a : Plan d r c) (s : Memory) : Prop extends Cycle a s where
  power : s 21 = a.shape.power
  base : s 202 = (a.delta : ℤ)

theorem Fixed.keep {ptr : ℕ} (h : Fixed a s) (hi : 256 < ptr)
    (fr : SameOutside (cell ptr) s u) : Fixed a u := by
  refine ⟨⟨(fr _ ?_).trans h.one,(fr _ ?_).trans h.rows,(fr _ ?_).trans h.rank,
    (fr _ ?_).trans h.cut⟩,(fr _ ?_).trans h.power,(fr _ ?_).trans h.base⟩ <;>
    rw [cell,Finset.mem_insert,mem_rg] <;> omega

variable {i : Fin c}

theorem flags (C : Cache (15*d+r)) (h : Fixed a s) (i : Fin c) (idx : s 30 = (i.val : ℤ)) :
    ∃ u, ExactRun (a.window C) (block flagOps) s u 4 {34,35} ∧
      u 34 = flag (i.castLE a.hk) a.shape.rows ∧ u 35 = flag (i.castLE a.hk) a.shape.cut := by
  let W := a.window C
  have room : 256 < W.hi := (a.layout C).room
  have n : a.shape.n ≤ W.hi := a.rankTop C
  have top := i.isLt.le.trans (a.hk.trans n)
  have rows : a.shape.rows ≤ W.hi := (Nat.le_add_right ..).trans n
  have cut := a.shape.cut_le.trans rows
  have w1 : bits (s 30) ≤ (W.env 0).width := idx ▸ address_word top
  have w2 : bits (s 24) ≤ (W.env 0).width := h.rows ▸ address_word rows
  have w3 : bits (s 25) ≤ (W.env 0).width := h.rank ▸ address_word n
  have w4 : bits (s 29) ≤ (W.env 0).width := h.cut ▸ address_word cut
  have w5 : bits (s 30 - s 24) ≤ (W.env 0).width := by rw [idx,h.rows]; exact Loop.address_diff top rows
  have w6 : bits (s 30 - s 29) ≤ (W.env 0).width := by rw [idx,h.cut]; exact Loop.address_diff top cut
  have safe : safeBlock W flagOps s := by
    simp [flagOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,memoryAddresses,
      operands,Finsupp.update_apply,w1,w2,w3,w4,w5,w6]
    omega
  have wr : writesIn {34,35} flagOps s := by
    simp [flagOps,writesIn,Named.Op.lower,writeAddress]
  refine ⟨_,ExactRun.ofBlock _ safe wr,?_,?_⟩ <;>
    simp [flagOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,idx,h.rows,h.rank,h.cut,flag,Plan.shape]

theorem scale (C : Cache (15*d+r)) (h : Fixed a s) (i : Fin c)
    (row : s 34 = flag (i.castLE a.hk) a.shape.rows)
    (cut : s 35 = flag (i.castLE a.hk) a.shape.cut) :
    ∃ u, ExactRun (a.window C) (block scaleOps) s u 5 {33,35} ∧
      u 33 = a.shape.D (i.castLE a.hk) := by
  have room := (a.layout C).room
  have wide := a.levelWide C
  have hr : a.shape.rows ≤ 15*d+r := Nat.le_add_right ..
  have r1 : bits (s 34) ≤ 1 := row ▸ flag_bits _ hr
  have c1 : bits (s 35) ≤ 1 := cut ▸ flag_bits _ (a.shape.cut_le.trans hr)
  have wp : bits (s 21) ≤ a.J+1 := h.power ▸ a.shape.power_bits
  have one : bits (s 22) ≤ 1 := by rw [h.one]; decide
  have diff := bits_sub_bound _ _ wp (one.trans (by omega))
  have p1 : bits (s 34 * (s 21 - s 22)) ≤ a.J+3 := (bits_mul_bound ..).trans (by omega)
  have p2 : bits (s 35 * s 21) ≤ a.J+2 := (bits_mul_bound ..).trans (by omega)
  have mid := bits_sub_bound _ _ (one.trans (show 1 ≤ a.J+3 by omega)) p1
  have safe : safeBlock (a.window C) scaleOps s := by
    simp [scaleOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,memoryAddresses,
      operands,Finsupp.update_apply]
    omega
  have wr : writesIn {33,35} scaleOps s := by
    simp [scaleOps,writesIn,Named.Op.lower,writeAddress]
  refine ⟨_,ExactRun.ofBlock _ safe wr,?_⟩
  rw [← diag_eq]
  simp [scaleOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,h.one,h.power,row,cut]
  rfl

theorem store (C : Cache (15*d+r)) (i : Fin c) (base : s 202 = (a.delta : ℤ))
    (index : s 30 = (i.val : ℤ)) (value : s 33 = a.shape.D (i.castLE a.hk)) :
    ∃ u, ExactRun (a.window C) (block storeOps) s u 2 (cell (a.delta+i.val)) ∧
      u 30 = (i.val : ℤ) ∧ u (a.delta+i.val) = a.shape.D (i.castLE a.hk) := by
  have hi : 256 < a.delta := a.separate.deltaHigh
  have top : a.delta+c ≤ (a.window C).hi := (a.layout C).deltaEnd
  have wi := CenterRAM.addrWord (W:=a.window C) (show i.val ≤ (a.window C).hi by omega)
  have wd := CenterRAM.addrWord (W:=a.window C) (show a.delta ≤ (a.window C).hi by omega)
  have wa : bits ((a.delta : ℤ)+i.val) ≤ ((a.window C).env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have eq : ((a.delta : ℤ)+i.val).toNat = a.delta+i.val := by omega
  have data : bits (s 33) ≤ ((a.window C).env 0).width := by
    rw [value]
    apply (ShearRAM.shear_word a.shape.M a.J (i.castLE a.hk) (i.castLE a.hk)).trans
    unfold ShearRAM.shearBits
    have := a.levelWide C
    omega
  have safe : safeBlock (a.window C) storeOps s := by
    simp [storeOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,memoryAddresses,
      operands,Finsupp.update_apply,base,index,eq,wa,data]
    omega
  have wr : writesIn (cell (a.delta+i.val)) storeOps s := by
    simp [storeOps,writesIn,Named.Op.lower,writeAddress,eval,Finsupp.update_apply,cell,
      mem_rg,base,index,eq]
  refine ⟨_,ExactRun.ofBlock _ safe wr,?_,?_⟩ <;>
    simp [storeOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,base,index,value,eq,
      show 30 ≠ a.delta+i.val by omega]

theorem diag_step (C : Cache (15*d+r)) (h : Fixed a s) (i : Fin c)
    (idx : s 30 = ((i.val+1 : ℕ) : ℤ)) :
    ∃ u, ExactRun (a.window C) diagBody s u 12 (cell (a.delta+i.val)) ∧
      u 30 = (i.val : ℤ) ∧ u (a.delta+i.val) = a.shape.D (i.castLE a.hk) := by
  have room := (a.layout C).room
  have count : bits (s 30) ≤ ((a.window C).env 0).width := by
    rw [idx]
    exact address_word (i.isLt.trans_le (a.layout C).cut)
  have one : bits (s 22) ≤ ((a.window C).env 0).width := by
    rw [h.one]
    exact address_word (i:=1) (by omega)
  have safe : safeBlock (a.window C) downOps s := by
    simp [downOps,safeBlock,safeOp,Named.Op.lower,instruction,operands,memoryAddresses,count,one]
    omega
  have wr : writesIn {30} downOps s := by simp [downOps,writesIn,Named.Op.lower,writeAddress]
  have first := ExactRun.ofBlock _ safe wr
  have small : ({30} : Finset ℕ) ⊆ rg 30 6 := by decide
  have part : ({34,35} : Finset ℕ) ⊆ rg 30 6 := by decide
  have last : ({33,35} : Finset ℕ) ⊆ rg 30 6 := by decide
  have sub : rg 30 6 ⊆ cell (a.delta+i.val) := Finset.subset_insert ..
  have high : 256 < a.delta+i.val := a.separate.deltaHigh.trans_le (Nat.le_add_right ..)
  have init := first.enlarge (small.trans sub)
  have cur : evalBlock downOps s 30 = (i.val : ℤ) := by
    simp [downOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,idx,h.one]
  have f := h.keep high init.frame
  obtain ⟨v,p,x,y⟩ := flags C f i cur
  have fv := f.keep high (p.frame.mono (part.trans sub))
  obtain ⟨w,q,z⟩ := scale C fv i x y
  have fw := fv.keep high (q.frame.mono (last.trans sub))
  have pos := (q.frame 30 (by decide)).trans ((p.frame 30 (by decide)).trans cur)
  obtain ⟨u,b,out,val⟩ := store C i fw.base pos z
  exact ⟨u,init.seq ((p.enlarge (part.trans sub)).seq ((q.enlarge (last.trans sub)).seq b)),out,val⟩

#print axioms diagText
#print axioms diag_step

end CVPRelease.ChartPack
