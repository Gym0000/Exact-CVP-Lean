import ExactCVP.ReleaseFuelRateRelease

/-! # Realizing the input ports in arbitrary memory and at arbitrary PC -/
namespace CVPRelease.FuelRate

open LinftySVP.Algorithm (Memory Program State run)
open Spec (Basis Coeff)
open RSA.RAM.Lib (WordsAt)
open RSA.RAM.Lib.Compose (mem_rg)
open CVPBase.Distance (denominator)

variable {m n p x y : ℕ} {q : ℤ}

/-- One example of a valid layout. The high fields start at p, and the
four old arrays follow without any unused cells. -/
def packedSite (p m n K R pc : ℕ) : Site :=
  ⟨CorrSpace.dense (p+(2+2*(m*n))) 0 m n K R,p,pc⟩

def packed (p : ℕ) (A : Basis m n) (t : Fin m → ℚ) (us xs : List (Coeff n))
    (a d x y : ℕ) (b q : ℤ) (pc : ℕ) : Call :=
  ⟨m,n,(packedSite p m n us.length xs.length pc).plan,A,t,us,xs,p,a,d,x,y,b,q,pc⟩

theorem packed_room (p : ℕ) (A : Basis m n) (t : Fin m → ℚ) (us xs : List (Coeff n))
    (a d x y : ℕ) (b q : ℤ) (pc : ℕ) :
    p + (Spec.basisFields A).length ≤ (packed p A t us xs a d x y b q pc).plan.free := by
  simp only [Wire.basisFields_length,packed,packedSite,CorrSpace.dense]
  omega

/-- This construction is solely an entry witness. Packing is outside
the charged program. In particular the initial register 126 is arbitrary. -/
theorem exists_ready (high : 258 ≤ p) (A : Basis m n) (t : Fin m → ℚ)
    (us xs : List (Coeff n)) (a d : ℕ) (hx : 0 < x) (hy : 0 < y) (b : ℤ) (hq : 0 < q)
    (pc clock peak : ℕ) (old : Memory) :
    let c := packed p A t us xs a d x y b q pc
    ∃ s : State, s.pc = pc ∧ s.time = clock ∧ s.peak = peak ∧ Ready c s ∧
      s.mem 126 = old 126 ∧ ∀ i ≥ c.plan.free, s.mem i = old i := by
  intro c
  let first := p+(2+2*(m*n))
  have ht : 258 ≤ first := high.trans (Nat.le_add_right ..)
  have endAt : p+(Spec.basisFields A).length = first := by rw [Wire.basisFields_length]
  obtain ⟨v,data,fr⟩ := CorrSpace.supply_words old p (Spec.basisFields A)
  let args : List ℤ := [p,d,x,y,v 134,v 135,a,denominator A t,b,q]
  obtain ⟨w,bank,fr'⟩ := CorrSpace.supply_words v 130 args
  have regs : w 130 = (p:ℤ) ∧ w 131 = (d:ℤ) ∧ w 132 = (x:ℤ) ∧ w 133 = (y:ℤ) ∧
      w 136 = (a:ℤ) ∧ w 137 = (denominator A t:ℤ) ∧ w 138 = b ∧ w 139 = q := by
    exact ⟨bank ⟨0,by simp [args]⟩,bank ⟨1,by simp [args]⟩,bank ⟨2,by simp [args]⟩,bank ⟨3,by simp [args]⟩,
      bank ⟨6,by simp [args]⟩,bank ⟨7,by simp [args]⟩,bank ⟨8,by simp [args]⟩,bank ⟨9,by simp [args]⟩⟩
  obtain ⟨u,entry,keep⟩ := CorrSpace.exists_entry ht 0 A t us xs w
  let mem := u.update 126 (old 126)
  have same (i : ℕ) (ne : i ≠ 126) : mem i = u i := by simp [mem,Finsupp.update_apply,ne]
  have low (i : ℕ) (lo : 130 ≤ i) (hi : i ≤ 139) : mem i = w i :=
    (same i (by omega)).trans (keep i (.inr lo) (.inl (by omega)))
  have len : args.length = 10 := rfl
  have before (i : ℕ) (lo : p ≤ i) (hi : i < first) : mem i = v i :=
    (same i (by omega)).trans ((keep i (.inr (by omega)) (.inl hi)).trans
      (fr' i (by rw [mem_rg,len]; omega)))
  have free : first ≤ c.plan.free := by
    change first ≤ first+m*n+m+us.length*n+xs.length*n
    omega
  have later (i : ℕ) (hi : c.plan.free ≤ i) : mem i = old i := by
    have top := free.trans hi
    exact (same i (by omega)).trans ((keep i (.inr (by omega)) (.inr hi)).trans
      ((fr' i (by rw [mem_rg,len]; omega)).trans (fr i (by rw [mem_rg,endAt]; omega))))
  obtain ⟨base,depth,num,den,allow,mult,margin,divisor⟩ := regs
  have ports := entry.args
  have targetHigh : 258 ≤ c.plan.target := ht.trans (Nat.le_add_right ..)
  refine ⟨⟨pc,mem,false,clock,peak⟩,rfl,rfl,rfl,?_,by simp [mem],later⟩
  refine ⟨⟨⟨⟨(same 120 (by decide)).trans ports.rows,(same 121 (by decide)).trans ports.cols,
    (low 130 le_rfl (by decide)).trans base⟩,(low 131 (by decide) (by decide)).trans depth,
    (low 132 (by decide) (by decide)).trans num,(low 133 (by decide) (by decide)).trans den⟩,
    high,?_,⟨(low 136 (by decide) (by decide)).trans allow,
      (low 137 (by decide) (by decide)).trans mult,(low 138 (by decide) (by decide)).trans margin,
      (low 139 (by decide) le_rfl).trans divisor⟩,
    ⟨(same 122 (by decide)).trans ports.matrix,(same 123 (by decide)).trans ports.target,
      (same 124 (by decide)).trans ports.moves,(same 125 (by decide)).trans ports.number,
      (same 127 (by decide)).trans ports.input,(same 128 (by decide)).trans ports.count,
      (same 129 (by decide)).trans ports.free⟩,entry.bounds,ht,targetHigh,
    ⟨?_,?_,?_,?_⟩,rfl,rfl⟩,⟨hx,hy⟩,hq⟩
  · intro i
    exact (before _ (Nat.le_add_right ..) ((Nat.add_lt_add_left i.isLt _).trans_eq endAt)).trans
      (data i)
  · intro i j
    have lo : 258 ≤ c.plan.matrix := ht
    exact (same (c.plan.matrix+i.val*n+j.val) (by omega)).trans (entry.matrix i j)
  · intro i
    exact (same (c.plan.target+i.val) (by omega)).trans (entry.target i)
  · have lo : 257 ≤ c.plan.moves := entry.bounds.moves
    exact CorrBatch.Rows.keep (p := c.plan.moves) entry.moves (fun i _ _ => same i (by omega))
  · have lo : 258 ≤ c.plan.roots := entry.bounds.roots
    exact CorrBatch.Rows.keep (p := c.plan.roots) entry.rows (fun i _ _ => same i (by omega))

theorem relocated (high : 258 ≤ p) (A : Basis m n) (t : Fin m → ℚ)
    (us xs : List (Coeff n)) (a d : ℕ) (hx : 0 < x) (hy : 0 < y) (b : ℤ) (hq : 0 < q)
    (pre post : Program) (clock peak : ℕ) (old : Memory) :
    let c := packed p A t us xs a d x y b q pre.length
    let H := pre ++ ListFuel.program pre.length ++ post
    ∃ s z k, s.pc = pre.length ∧ s.time = clock ∧ s.peak = peak ∧ Ready c s ∧
      s.mem 126 = old 126 ∧ (∀ i ≥ c.plan.free, s.mem i = old i) ∧
      Return c H s z k (workspaceBits c) (cost c) ∧
      WordsAt z.mem p (Spec.basisFields A) ∧ (∀ i ≥ c.endAt, z.mem i = old i) := by
  intro c H
  obtain ⟨s,pc,time,level,load,dirt,fr⟩ :=
    exists_ready high A t us xs a d hx hy b hq pre.length clock peak old
  have loc : Guest.Placed H s.pc (ListFuel.program s.pc) := by
    rw [pc]
    exact PublicCopy.placed_append pre post ListFuel.program
  obtain ⟨z,k,ret,_,_⟩ := release load loc
  have ordered : c.plan.free ≤ c.endAt :=
    c.capacity.1.trans ((Nat.le_add_right ..).trans c.capacity.2.1)
  exact ⟨s,z,k,pc,time,level,load,dirt,fr,ret,ret.path.fields (packed_room ..),
    fun i hi => (ret.path.tail i hi).trans (fr i (ordered.trans hi))⟩

#print axioms packedSite
#print axioms packed
#print axioms exists_ready
#print axioms relocated

end CVPRelease.FuelRate
