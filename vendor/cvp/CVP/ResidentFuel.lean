module

public import CVP.ResidentRound

/-! # Charged pass counter for the resident correction loop

The budget is the ninth word after the score table. The gate returns -1
in register 3 on exhaustion. A normal return has 0 there, the actual
index of the leading zero move. A positive index triggers another test.
-/

@[expose] public section
namespace CVP.ResidentFuel
open LinftySVP.Algorithm CVPBase.RAM CVPBase.Distance CVPBase.Selection

def gate (e : ℕ) : Program := [
  .add 4 26 27, .const 5 8, .add 4 4 5, .load 5 4,
  .jmpPos 5 (e+7), .const 3 (-1), .jmpPos 27 (e+120),
  .const 1 1, .sub 5 5 1, .store 4 5]

def code (e : ℕ) : Program :=
  gate e ++ ResidentRound.code (e+10) ++ [.jmpPos 3 e]

@[simp] theorem code_length (e : ℕ) : (code e).length = 120 := rfl

def width (e base N K : ℕ) := (e+120).size + (base+N+8).size + K.size + 8

variable {P : Program} {e base N w a K k : ℕ} {m : Memory}

private theorem fetch (h : Structured.At P e (gate e)) (i : ℕ) (op : Instr)
    (hi : (gate e)[i]? = some op) : P[e + i]? = some op :=
  (h _ (List.getElem?_eq_some_iff.mp hi).choose).trans hi

structure Control (e base N K w : ℕ) : Prop where
  low : 30 ≤ base
  target : (e+120).size ≤ w
  last : (base+N+8).size ≤ w
  fuel : K.size ≤ w
  small : 8 ≤ w

theorem bounds (e N K : ℕ) (h : 30 ≤ base) : Control e base N K (width e base N K) := by
  refine ⟨h,?_,?_,?_,?_⟩ <;> unfold width <;> omega

theorem read (h : Structured.At P e (gate e)) (c : Control e base N K w)
    (table : m 26 = ↑base) (cnt : m 27 = ↑N)
    (fuel : m (base+N+8) = ↑k) (limit : k ≤ K) :
    ∃ r, Path P 8 (Row.rate w) e m (e+4) r 4 ∧ r 4 = ↑(base+N+8) ∧ r 5 = ↑k := by
  let b := m.update 4 ((base:ℤ)+N)
  let u := b.update 5 8
  let z := u.update 4 ((base:ℤ)+N+8)
  have sm (j : ℕ) (hj : j ≤ base+N+8) : j.size ≤ w :=
    (Nat.size_le_size hj).trans c.last
  have p : Path P 8 (Row.rate w) e m (e+1) b 1 :=
    Batch.add_reg (fetch h 0 (.add 4 26 27) rfl) (by decide) (by decide) (by decide)
      (by decide) table cnt (sm _ (by omega)) (sm _ (by omega))
  have q : Path P 8 (Row.rate w) (e+1) b (e+2) u 1 := by
    refine .one (fetch h 1 (.const 5 8) rfl) rfl rfl ?_
    change 8 ≤ Row.rate w
    unfold Row.rate; omega
  have s : Path P 8 (Row.rate w) (e+2) u (e+3) z 1 :=
    Batch.add_reg (fetch h 2 (.add 4 4 5) rfl) (by decide) (by decide) (by decide)
      (by decide) (show u 4 = (base:ℤ)+N by simp [u,b,Finsupp.update_apply])
      (show u 5 = 8 by simp [u]) (by rw [← Nat.cast_add]; exact sm _ (by omega))
      (show 4 ≤ w by have := c.small; omega)
  have body := (p.seq q).seq s
  have ptr : z 4 = ↑(base+N+8) := by simp [z]
  have cell := (body.frame (by omega : 8 ≤ base+N+8)).trans fuel
  have load : Path P 8 (Row.rate w) (e+3) z (e+4) (z.update 5 ↑k) 1 := by
    refine .one (fetch h 3 (.load 5 4) rfl) rfl ?_ ?_
    · simp only [FasterSVP.RAM.Instr.exec, ptr,Int.toNat_natCast,cell]
    · change 7 + bits (z 4) + bits (z (z 4).toNat) ≤ Row.rate w
      rw [ptr,Int.toNat_natCast,cell]
      change 7 + (base+N+8).size + k.size ≤ Row.rate w
      have := c.last
      have := (Nat.size_le_size limit).trans c.fuel
      unfold Row.rate; omega
  exact ⟨_, body.seq load, by simp [Finsupp.update_apply,ptr], by simp⟩

theorem exhausted (h : Structured.At P e (gate e)) (c : Control e base N K w)
    (table : m 26 = ↑base) (cnt : m 27 = ↑N) (hn : 0 < N)
    (fuel : m (base+N+8) = 0) :
    ∃ r, Path P 8 (Row.rate w) e m (e+120) r 7 ∧ r 3 = -1 := by
  obtain ⟨a,p,_,zero⟩ := read (k := 0) h c table cnt fuel (Nat.zero_le _)
  have test : Path P 8 (Row.rate w) (e+4) a (e+5) a 1 := by
    refine .one (fetch h 4 (.jmpPos 5 (e+7)) rfl) rfl ?_ ?_
    · simp [FasterSVP.RAM.Instr.exec,zero]
    · change 4 + (e+7).size + bits (a 5) ≤ Row.rate w
      rw [zero]
      have := (Nat.size_le_size (by omega : e+7 ≤ e+120)).trans c.target
      change 4 + (e+7).size + 0 ≤ Row.rate w
      unfold Row.rate; omega
  let b := a.update 3 (-1)
  have tag : Path P 8 (Row.rate w) (e+5) a (e+6) b 1 := by
    refine .one (fetch h 5 (.const 3 (-1)) rfl) rfl rfl ?_
    change 4 ≤ Row.rate w
    unfold Row.rate; omega
  have b27 := (((p.seq test).seq tag).frame (by decide : 8 ≤ 27)).trans cnt
  have skip : Path P 8 (Row.rate w) (e+6) b (e+120) b 1 := by
    refine .one (fetch h 6 (.jmpPos 27 (e+120)) rfl) rfl ?_ ?_
    · simp [FasterSVP.RAM.Instr.exec,b27,hn]
    · change 6 + (e+120).size + bits (b 27) ≤ Row.rate w
      rw [b27]
      change 6 + (e+120).size + N.size ≤ Row.rate w
      have := (Nat.size_le_size (by omega : N ≤ base+N+8)).trans c.last
      have := c.target
      unfold Row.rate; omega
  exact ⟨_, ((p.seq test).seq tag).seq skip, by simp [b]⟩

theorem decrement (h : Structured.At P e (gate e)) (c : Control e base N K w)
    (table : m 26 = ↑base) (cnt : m 27 = ↑N)
    (fuel : m (base+N+8) = ↑(k+1)) (limit : k+1 ≤ K) :
    ∃ r, Path P (base+N+9) (Row.rate w) e m (e+10) r 8 ∧
      r (base+N+8) = ↑k ∧ ∀ i, 8 ≤ i → i ≠ base+N+8 → r i = m i := by
  obtain ⟨a,p,ptr,left⟩ := read h c table cnt fuel limit
  have hk := (Nat.size_le_size limit).trans c.fuel
  have test : Path P 8 (Row.rate w) (e+4) a (e+7) a 1 := by
    refine .one (fetch h 4 (.jmpPos 5 (e+7)) rfl) rfl ?_ ?_
    · simp [FasterSVP.RAM.Instr.exec,left]
    · change 4 + (e+7).size + bits (a 5) ≤ Row.rate w
      rw [left]
      change 4 + (e+7).size + (k+1).size ≤ Row.rate w
      have := (Nat.size_le_size (by omega : e+7 ≤ e+120)).trans c.target
      unfold Row.rate; omega
  let b := a.update 1 1
  have one : Path P 8 (Row.rate w) (e+7) a (e+8) b 1 := by
    refine .one (fetch h 7 (.const 1 1) rfl) rfl rfl ?_
    change 3 ≤ Row.rate w
    unfold Row.rate; omega
  let z := b.update 5 ↑k
  have b5 : b 5 = ↑(k+1) := by simp [b,Finsupp.update_apply,left]
  have b1 : b 1 = 1 := by simp [b]
  have dec : Path P 8 (Row.rate w) (e+8) b (e+9) z 1 := by
    refine .one (fetch h 8 (.sub 5 5 1) rfl) rfl ?_ ?_
    · simp [FasterSVP.RAM.Instr.exec,b5,b1,z]
    · change 8 + bits (b 5) + bits (b 1) ≤ Row.rate w
      rw [b5,b1]
      change 8 + (k+1).size + 1 ≤ Row.rate w
      unfold Row.rate; omega
  let r := z.update (base+N+8) (z 5)
  have z4 : z 4 = ↑(base+N+8) := by simp [z,b,Finsupp.update_apply,ptr]
  have z5 : z 5 = ↑k := by simp [z]
  have put : Path P (base+N+9) (Row.rate w) (e+9) z (e+10) r 1 := by
    refine .store (fetch h 9 (.store 4 5) rfl) z4 (by omega) ?_
    change 7 + bits (z 4) + bits (z 5) ≤ Row.rate w
    rw [z4,z5]
    change 7 + (base+N+8).size + k.size ≤ Row.rate w
    have := c.last
    have := (Nat.size_le_size (Nat.le_succ k)).trans hk
    unfold Row.rate; omega
  have body := ((p.seq test).seq one).seq dec
  refine ⟨r,(body.widen (by omega)).seq put,by simp [r,z5],?_⟩
  intro i hi ne
  exact (show r i = z i by simp [r,Finsupp.update_apply,ne]).trans (body.frame hi)

end CVP.ResidentFuel
