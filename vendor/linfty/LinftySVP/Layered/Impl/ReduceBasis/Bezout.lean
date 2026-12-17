module

public import LinftySVP.Layered.Impl.ReduceBasis.Euclid

@[expose] public section


/-! Signed extended gcd as required by C5.completion. The Bézout
coefficients are the two particular Mathlib outputs on every signed input. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Bezout
open Algorithm Structured Kit
open FasterSVP.GDD26.Lib.Binary (gcdIterations gcdIterations_le_size)

def tests : Ops := [.const 40 0, .sub 36 40 20, .sub 37 40 21]
def signCode (test dst : Fin 256) : Text :=
  .ifPos test (block [.const dst (-1)]) (block [.const dst 1])
def initRows : Ops := [.mul 30 20 41, .mul 33 21 42, .const 31 1, .const 32 0,
  .const 34 0, .const 35 1]
def finish : Ops := [.mul 34 34 41, .mul 35 35 42]

def code : Text := .seq (block tests) (.seq (signCode 36 41) (.seq (signCode 37 42)
  (.seq (block initRows) (.seq Euclid.code (block finish)))))

def writes : Finset ℕ := insert ctl (Finset.Icc 30 42)

def polarity (x : ℤ) : ℤ := if x < 0 then -1 else 1

theorem magnitude (x : ℤ) : x * polarity x = (x.natAbs : ℤ) := by
  cases x <;> simp [polarity]

theorem leftSign (x y : ℤ) :
    (Nat.gcdA x.natAbs y.natAbs)*polarity x = Int.gcdA x y := by
  cases x <;> simp [polarity,Int.gcdA]

theorem rightSign (x y : ℤ) :
    (Nat.gcdB x.natAbs y.natAbs)*polarity y = Int.gcdB x y := by
  cases y <;> simp [polarity,Int.gcdB]

theorem polarity_width (x : ℤ) : bits (polarity x) = 1 := by
  unfold polarity; split <;> rfl

theorem signPath (test dst : Fin 256) (w : Window) (m : Memory) (x : ℤ)
    (reg : m test.val = -x) (room : 256 < w.hi) (width : bits x ≤ (w.env 0).width)
    (one : 1 ≤ (w.env 0).width) :
    ∃ u k, Steps w (signCode test dst) m u k ∧ k ≤ 4 ∧
      SameOutside {ctl,dst.val} m u ∧ u dst.val = polarity x := by
  have guardWidth : bits (m test.val) ≤ (w.env 0).width := by simpa [reg,bits,FasterSVP.RAM.bits] using width
  have dr := dst.isLt.trans room
  have noCtl : dst.val ≠ ctl := Nat.ne_of_lt dst.isLt
  have lit (n : ℤ) (hn : bits n ≤ (w.env 0).width) :
      Steps w (block [.const dst n]) m (m.update dst.val n) 1 := by
    have safe : safeBlock w [.const dst n] m := by
      simpa [safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands] using And.intro dr hn
    simpa [evalBlock,Named.Op.lower,bank,Op.eval] using Steps.block _ safe
  have keep (n : ℤ) : SameOutside {ctl,dst.val} m (m.update dst.val n) :=
    (SameOutside.refl _ _).update (by simp) _
  by_cases neg : x < 0
  · have on : 0 < m test.val := by omega
    exact ⟨_,_,Steps.ifTrue on room guardWidth (lit (-1) one),by decide,keep _,
      by simp [Finsupp.update_apply,polarity,neg]⟩
  · have off : ¬0 < m test.val := by omega
    exact ⟨_,_,Steps.ifFalse off room guardWidth (lit 1 one),by decide,
      (keep _).update (by simp) _, by simp [Finsupp.update_apply,polarity,neg,noCtl]⟩

structure Ready (m : Memory) (x y : ℤ) : Prop where
  xReg : m 20 = x
  yReg : m 21 = y
  zero : m 40 = 0
  xSign : m 41 = polarity x
  ySign : m 42 = polarity y

theorem signPaths (w : Window) (m : Memory) (x y : ℤ)
    (xr : m 20 = x) (yr : m 21 = y) (room : 256 < w.hi)
    (wx : bits x ≤ (w.env 0).width) (wy : bits y ≤ (w.env 0).width)
    (one : 1 ≤ (w.env 0).width) :
    ∃ u v t i j, Steps w (block tests) m u 3 ∧ Steps w (signCode 36 41) u v i ∧
      Steps w (signCode 37 42) v t j ∧ i ≤ 4 ∧ j ≤ 4 ∧ SameOutside writes m t ∧ Ready t x y := by
  let u := evalBlock tests m
  have safe : safeBlock w tests m := by
    simp [tests,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,operands,
      memoryAddresses,Finsupp.update_apply,xr,yr,show bits 0 = 0 from rfl]
    omega
  have touched : writesIn writes tests m := by
    simp [writes,writesIn,tests,Named.Op.lower,bank,Op.writeAddress]
  have data : u 36 = -x ∧ u 37 = -y ∧ u 40 = 0 ∧ u 20 = x ∧ u 21 = y := by
    simp [u,tests,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,xr,yr]
  obtain ⟨v,i,first,ic,fi,px⟩ := signPath 36 41 w u x data.1 room wx one
  obtain ⟨t,j,second,jc,se,py⟩ := signPath 37 42 w v y
    ((fi 37 (by decide)).trans data.2.1) room wy one
  have outside := (evalBlock_frame touched).trans
    ((fi.mono (show {ctl,41} ⊆ writes by decide)).trans (se.mono (show {ctl,42} ⊆ writes by decide)))
  have keep (i : ℕ) (early : i ∉ ({ctl,41} : Finset ℕ)) (late : i ∉ ({ctl,42} : Finset ℕ)) :
      t i = u i := (se i late).trans (fi i early)
  exact ⟨u,v,t,i,j,Steps.block _ safe,first,second,ic,jc,outside,
    (keep 20 (by decide) (by decide)).trans data.2.2.2.1,
    (keep 21 (by decide) (by decide)).trans data.2.2.2.2,
    (keep 40 (by decide) (by decide)).trans data.2.2.1,(se 41 (by decide)).trans px,py⟩

theorem prepareRows {w : Window} {m : Memory} {x y : ℤ} (h : Ready m x y)
    (room : 256 < w.hi) (wx : bits x ≤ (w.env 0).width) (wy : bits y ≤ (w.env 0).width)
    (one : 1 ≤ (w.env 0).width) :
    let u := evalBlock initRows m
    Steps w (block initRows) m u 6 ∧ SameOutside writes m u ∧
      Euclid.Rows u x.natAbs 1 0 y.natAbs 0 1 ∧ u 41 = polarity x ∧ u 42 = polarity y := by
  obtain ⟨xr,yr,zr,px,py⟩ := h
  have safe : safeBlock w initRows m := by
    simp [initRows,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,operands,
      memoryAddresses,Finsupp.update_apply,xr,yr,px,py,polarity_width,show bits 0 = 0 from rfl,show bits 1 = 1 from rfl]
    omega
  have touched : writesIn writes initRows m := by
    simp [writes,writesIn,initRows,Named.Op.lower,bank,Op.writeAddress]
  refine ⟨Steps.block _ safe,evalBlock_frame touched,?_,?_,?_⟩
  case refine_1 => constructor <;> simp [evalBlock,initRows,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,xr,yr,px,py,zr,magnitude]
  all_goals simp [evalBlock,initRows,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,xr,yr,px,py,magnitude]

/-- Inputs are 20 and 21. Outputs 33, 34 and 35 are respectively gcd,
gcdA and gcdB. The input widths alone suffice for the entire run. No heap
cell, packet register or break cell belongs to the write set. -/
theorem run {w : Window} {m : Memory} (x y : ℤ) (K : ℕ)
    (xr : m 20 = x) (yr : m 21 = y) (hx : x.natAbs ≤ K) (hy : y.natAbs ≤ K)
    (positive : 1 ≤ K) (room : 256 < w.hi) (words : K.size ≤ (w.env 0).width) :
    ∃ u k, Steps w code m u k ∧ k ≤ 22+30*x.natAbs.size ∧ SameOutside writes m u ∧
      u 33 = (Int.gcd x y : ℤ) ∧ u 34 = Int.gcdA x y ∧ u 35 = Int.gcdB x y ∧
      (u 34).natAbs ≤ K ∧ (u 35).natAbs ≤ K := by
  have one : 1 ≤ (w.env 0).width := (Nat.size_le_size positive).trans words
  have wx : bits x ≤ (w.env 0).width := (Nat.size_le_size hx).trans words
  have wy : bits y ≤ (w.env 0).width := (Nat.size_le_size hy).trans words
  obtain ⟨u,v,t,i,j,start,sx,sy,ic,jc,early,h⟩ := signPaths w m x y xr yr room wx wy one
  obtain ⟨init,ik,rows,px,py⟩ := prepareRows h room wx wy one
  have right : Euclid.ColumnBound x.natAbs 0 y.natAbs 1 K := ⟨by simp,positive,by simpa⟩
  obtain ⟨z,loop,lk,output⟩ := Euclid.run rows ⟨positive,by simp,by simpa⟩ right hx hy room words
  simp only [Nat.xgcdAux_val,Nat.xgcd_val] at output
  obtain ⟨g,u0,v0,bu,bv⟩ := output
  have zx := (lk 41 (by decide)).trans px
  have zy := (lk 42 (by decide)).trans py
  have wu : bits (z 34) ≤ (w.env 0).width := (Nat.size_le_size bu).trans words
  have wv : bits (z 35) ≤ (w.env 0).width := (Nat.size_le_size bv).trans words
  have safe : safeBlock w finish z := by
    simp [finish,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,operands,
      memoryAddresses,Finsupp.update_apply,zx,zy,polarity_width]
    omega
  have touched : writesIn writes finish z := by
    simp [writes,writesIn,finish,Named.Op.lower,bank,Op.writeAddress]
  have path := start.seq (sx.seq (sy.seq (init.seq (loop.seq (Steps.block finish safe)))))
  have length := gcdIterations_le_size y.natAbs x.natAbs
  have unsigned := lk.mono (show Euclid.writes ⊆ writes by decide)
  refine ⟨_,_,path,by change 3+(i+(j+(6+(15*_+3+2)))) ≤ _; omega,
    early.trans (ik.trans (unsigned.trans (evalBlock_frame touched))),?_⟩
  have ax : (polarity x).natAbs = 1 := by unfold polarity; split <;> rfl
  have ay : (polarity y).natAbs = 1 := by unfold polarity; split <;> rfl
  have read : evalBlock finish z 33 = z 33 ∧ evalBlock finish z 34 = z 34 * polarity x ∧
      evalBlock finish z 35 = z 35 * polarity y := by
    simp [finish,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,zx,zy]
  rw [read.1,read.2.1,read.2.2,Int.natAbs_mul,Int.natAbs_mul,ax,ay,Nat.mul_one,Nat.mul_one]
  exact ⟨g,by rw [u0,leftSign],by rw [v0,rightSign],bu,bv⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.Bezout
