import ExactCVP.ReleaseChartPackVariance

/-! # The common power of two and the partial cycle at level j+1 -/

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

open ShearMatrixRAM (doubleOps)
open CVP.CircleKeys (blocks)

def cycleOps : Ops :=
  [.const r[22] 1, .const r[23] 15, .mul r[24] r[23] r[100],
   .add r[25] r[24] r[101], .const r[28] 13, .add r[28] r[102] r[28],
   .emod r[29] r[28] r[23], .mul r[29] r[29] r[100],
   .ediv r[20] r[28] r[23], .const r[21] 1, .mul r[30] r[156] r[22]]
def powerText : Text := .seq (block cycleOps) (.whilePos r[20] (block doubleOps))
def powerTicks (a : Plan d r c) := 11+(a.shape.exponent*(2+3)+3)

theorem Plan.levelWide (a : Plan d r c) (C : Cache (15*d+r)) :
    a.J+16 ≤ ((a.window C).env 0).width :=
  le_trans (by unfold Plan.H; omega) (a.wide C)

theorem Plan.rankTop (a : Plan d r c) (C : Cache (15*d+r)) :
    15*d+r ≤ (a.window C).hi := by
  have := a.space C
  have := a.cacheTop
  omega

structure Cycle (a : Plan d r c) (s : Memory) : Prop where
  one : s 22 = 1
  rows : s 24 = (a.shape.rows : ℤ)
  rank : s 25 = (a.shape.n : ℤ)
  cut : s 29 = (a.shape.cut : ℤ)

structure Power (a : Plan d r c) (k : ℕ) (s : Memory) : Prop extends Cycle a s where
  left : s 20 = (k : ℤ)
  value : s 21 = ((2^(a.shape.exponent-k) : ℕ) : ℤ)
  count : s 30 = (c : ℤ)

structure Dimensions (a : Plan d r c) (s : Memory) : Prop where
  dim : s 100 = (d : ℤ)
  rest : s 101 = (r : ℤ)
  level : s 102 = (a.j : ℤ)
  cut : s 156 = (c : ℤ)

theorem cycle_run (C : Cache (15*d+r)) (h : Dimensions a s) :
    ∃ u, ExactRun (a.window C) (block cycleOps) s u 11 scratch ∧ Power a a.shape.exponent u := by
  let W := a.window C
  have room : 256 < W.hi := (a.layout C).room
  have width : a.j+1+16 ≤ (W.env 0).width := a.levelWide C
  have rank : 15*d+r ≤ W.hi := a.rankTop C
  have wd := CenterRAM.addrWord (W:=W) (show d ≤ W.hi by omega)
  have wr := CenterRAM.addrWord (W:=W) (show r ≤ W.hi by omega)
  have wc := CenterRAM.addrWord (W:=W) (show c ≤ W.hi from a.hk.trans rank)
  have rows : bits (15*(d : ℤ)) ≤ (W.env 0).width := by
    simpa using address_word (w:=W) (show 15*d ≤ W.hi by omega)
  have wj : addressBits a.j ≤ (W.env 0).width := (Setup.size_self _).trans (by omega)
  have wb : bits ((a.j : ℤ)+13) ≤ (W.env 0).width := by
    have t : bits ((a.j+13 : ℕ) : ℤ) ≤ (W.env 0).width := (Setup.size_self _).trans (by omega)
    simpa using t
  have wm : bits (((a.j : ℤ)+13)%15) ≤ (W.env 0).width := by
    have t : bits (((a.j+13)%15 : ℕ) : ℤ) ≤ (W.env 0).width := (Setup.size_self _).trans (by omega)
    simpa [Int.natCast_emod] using t
  have one : bits 1 ≤ 1 := by decide
  have x : bits 15 ≤ 4 := by decide
  have y : bits 13 ≤ 4 := by decide
  have safe : safeBlock W cycleOps s := by
    simp [cycleOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,memoryAddresses,
      operands,Finsupp.update_apply,h.dim,h.rest,h.level,h.cut]
    omega
  have wrt : writesIn scratch cycleOps s := by
    simp [cycleOps,writesIn,Named.Op.lower,writeAddress,mem_scratch]
  refine ⟨_,ExactRun.ofBlock _ safe wrt,⟨?_,?_,?_,?_⟩,?_,?_,?_⟩ <;>
    simp [cycleOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,h.dim,h.rest,h.level,
      h.cut,Plan.shape,Plan.J,ShearMatrixRAM.Request.n,ShearMatrixRAM.Request.rows,
      ShearMatrixRAM.Request.exponent,ShearMatrixRAM.Request.cut,blocks,
      Int.natCast_emod,Int.natCast_ediv]

variable {k : ℕ}

theorem Power.control (h : Power a k s) : Power a k (s.update ctl 1) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩ <;>
    simp [Finsupp.update_apply,show ctl = 256 from rfl,h.one,h.rows,h.rank,h.cut,
      h.left,h.value,h.count]

theorem power_step (C : Cache (15*d+r)) (bound : k < a.shape.exponent)
    (h : Power a (k+1) s) :
    ∃ u, ExactRun (a.window C) (block doubleOps) s u 2 scratch ∧ Power a k u := by
  have room := (a.layout C).room
  have wide := a.levelWide C
  have exp : a.shape.exponent ≤ a.J := a.shape.exp_le
  have wc : bits (s 20) ≤ ((a.window C).env 0).width := by
    rw [h.left,Setup.bits_nat]
    exact (Setup.size_self _).trans (by omega)
  have wp : bits (s 21) ≤ ((a.window C).env 0).width := by
    rw [h.value,Setup.bits_nat,Nat.size_pow]
    omega
  have one : bits (s 22) ≤ 1 := by rw [h.one]; decide
  have safe : safeBlock (a.window C) doubleOps s := by
    simp [doubleOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,memoryAddresses,
      operands,Finsupp.update_apply]
    omega
  have wrt : writesIn scratch doubleOps s := by
    simp [doubleOps,writesIn,Named.Op.lower,writeAddress,mem_scratch]
  have eq : a.shape.exponent-k = a.shape.exponent-(k+1)+1 := by omega
  refine ⟨_,ExactRun.ofBlock _ safe wrt,⟨?_,?_,?_,?_⟩,?_,?_,?_⟩ <;>
    simp [doubleOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,h.one,h.rows,h.rank,
      h.cut,h.left,h.value,h.count,eq,pow_succ,mul_two]

theorem power_run (C : Cache (15*d+r)) (h : Dimensions a s) :
    ∃ u, ExactRun (a.window C) powerText s u (powerTicks a) scratch ∧ Power a 0 u := by
  obtain ⟨v,p,init⟩ := cycle_run C h
  have top : a.shape.exponent ≤ (a.window C).hi :=
    a.shape.exp_le.trans (show a.J ≤ _ by simp only [Plan.window]; omega)
  obtain ⟨u,q,out,_⟩ := ExactRun.countdown (I:=Power a) (r:=r[20]) (ticks:=2)
    (b:=block doubleOps) (E:=scratch) (a.layout C).room (by decide) top
    (fun _ _ v => v.left) (fun _ _ v => v.control)
    (fun _ _ hk v => power_step C hk v) init
  exact ⟨u,p.seq q,out⟩

#print axioms powerText
#print axioms power_run

end CVPRelease.ChartPack
