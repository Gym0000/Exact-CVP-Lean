import ExactCVP.ReleaseIncumbentLift

/-! # Three original row pointers and the indirect RAM loads -/

namespace CVPRelease.Incumbent

open CVP.Checks.AVW.Minimum (Coord)
open CVP.Checks.AVW.Vectors (TripleIndex)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)

variable {a b c d T X Y Z w : ℕ} {W : Window} {m u : Memory}
    {J : Split.IntInput a b c d} {g : Split.BlockId a b c T}
    {p : TripleIndex a b c} {q : Option (TripleIndex a b c)} {o : Option (Coord T)}

variable {P Q R : ℕ}

structure Room (W : Window) (d P Q R : ℕ) : Prop where
  high : High P Q R
  pe : P+d ≤ W.hi
  qe : Q+d ≤ W.hi
  re : R+d ≤ W.hi

theorem Room.top (h : Room W d P Q R) : 256 < W.hi :=
  h.high.x.trans_le ((Nat.le_add_right ..).trans h.pe)

structure Source (J : Split.IntInput a b c d) (p : TripleIndex a b c) (P Q R : ℕ)
    (m : Memory) : Prop where
  xp : m 26 = (P : ℤ)
  yp : m 27 = (Q : ℤ)
  zp : m 28 = (R : ℤ)
  x : Edge.RowAt m P (J.x p.1)
  y : Edge.RowAt m Q (J.y p.2.1)
  z : Edge.RowAt m R (J.z p.2.2)

/-- Only 20–25 and control are used once the three pointers have been set. -/
def loopWrites : Finset ℕ := rg 20 6 ∪ {256}

theorem mem_loop {i : ℕ} : i ∈ loopWrites ↔ (20 ≤ i ∧ i < 26) ∨ i = 256 := by
  simp only [loopWrites, Finset.mem_union, mem_rg, Finset.mem_singleton]

theorem Source.keep (src : Source J p P Q R m) (high : High P Q R)
    (fr : SameOutside loopWrites m u) : Source J p P Q R u := by
  obtain ⟨hp,hq,hr⟩ := high
  exact ⟨(fr 26 (by decide)).trans src.xp, (fr 27 (by decide)).trans src.yp,
    (fr 28 (by decide)).trans src.zp,
    fun i => (fr _ (by rw [mem_loop]; omega)).trans (src.x i),
    fun i => (fr _ (by rw [mem_loop]; omega)).trans (src.y i),
    fun i => (fr _ (by rw [mem_loop]; omega)).trans (src.z i)⟩

theorem row_offset {n : ℕ} (i : Fin n) (he : P + n*d ≤ W.hi) :
    P + i.val*d + d ≤ W.hi ∧ bits ((i.val : ℤ)*d) ≤ (W.env 0).width := by
  have hend := Edge.row_end i d
  rw [← Nat.cast_mul]
  exact ⟨by omega, address_word (by omega)⟩

theorem pointer_exact (lay : Layout W a b c d T X Y Z w)
    (args : Args d X Y Z g m) (rows : Rows J X Y Z m) (lifted : Lifted p m) :
    let P := X + p.1.val*d
    let Q := Y + p.2.1.val*d
    let R := Z + p.2.2.val*d
    Room W d P Q R ∧ ∃ u, ExactRun W (block pointerOps) m u 6 work ∧ Source J p P Q R u := by
  intro P Q R
  obtain ⟨pe,wx⟩ := row_offset p.1 lay.xe
  obtain ⟨qe,wy⟩ := row_offset p.2.1 lay.ye
  obtain ⟨re,wz⟩ := row_offset p.2.2 lay.ze
  have room := lay.room
  have wd : addressBits d ≤ (W.env 0).width := address_word lay.dl
  have wi : addressBits p.1.val ≤ (W.env 0).width := address_word (p.1.isLt.le.trans lay.al)
  have wj : addressBits p.2.1.val ≤ (W.env 0).width := address_word (p.2.1.isLt.le.trans lay.bl)
  have wk : addressBits p.2.2.val ≤ (W.env 0).width := address_word (p.2.2.isLt.le.trans lay.cl)
  have wb : addressBits X ≤ (W.env 0).width := address_word (by omega)
  have wc : addressBits Y ≤ (W.env 0).width := address_word (by omega)
  have we : addressBits Z ≤ (W.env 0).width := address_word (by omega)
  have safe : safeBlock W pointerOps m := by
    simp [pointerOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, args.dim, args.xb, args.yb, args.zb,
      lifted.x, lifted.y, lifted.z, wd, wi, wj, wk, wb, wc, we, wx, wy, wz]
    omega
  have wr : writesIn work pointerOps m := by
    simp [pointerOps, writesIn, Named.Op.lower, Op.writeAddress, mem_work]
  have path := ExactRun.ofBlock _ safe wr
  have st := rows.keep lay.high (path.frame.mono (work_sub.trans scratch_sub))
  refine ⟨⟨⟨lay.high.x.trans_le (Nat.le_add_right ..), lay.high.y.trans_le (Nat.le_add_right ..),
    lay.high.z.trans_le (Nat.le_add_right ..)⟩,pe,qe,re⟩,
    _,path,?_,?_,?_,st.x _,st.y _,st.z _⟩ <;>
    simp [pointerOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      args.dim, args.xb, args.yb, args.zb, lifted.x, lifted.y, lifted.z, P, Q, R]

structure Live (m : Memory) (k : ℕ) (v : ℤ) : Prop where
  one : m 20 = 1
  count : m 21 = (k : ℤ)
  acc : m 22 = v

theorem start_exact (room : Room W d P Q R) (dim : m 133 = (d : ℤ)) :
    ∃ u, ExactRun W (block startOps) m u 3 loopWrites ∧ Live u d 0 := by
  have top := room.top
  have wd : addressBits d ≤ (W.env 0).width := address_word ((Nat.le_add_left ..).trans room.pe)
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have zero : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have safe : safeBlock W startOps m := by
    simp [startOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, dim, wd, one, zero]
    omega
  have wr : writesIn loopWrites startOps m := by
    simp [startOps, writesIn, Named.Op.lower, Op.writeAddress, mem_loop]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  constructor <;> simp [startOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, dim]

/-- A physical load sees the row word, even after any of the preceding
address computations or loads in this body. -/
theorem read_bounds (i : Fin d) (hp : 256 < P) (pe : P+d ≤ W.hi) :
    addressBits P ≤ (W.env 0).width ∧ bits ((P : ℤ) + i.val) ≤ (W.env 0).width ∧
    ((P : ℤ) + i.val).toNat = P + i.val ∧ P + i.val < W.hi ∧
    P + i.val ≠ 21 ∧ P + i.val ≠ 23 ∧ P + i.val ≠ 24 ∧ P + i.val ≠ 25 := by
  have added : bits ((P : ℤ) + i.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  exact ⟨address_word (by omega), added, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem read_exact {v : ℤ} (i : Fin d) (room : Room W d P Q R)
    (src : Source J p P Q R m) (live : Live m (i.val+1) v) (fits : Fits J w)
    (wide : w ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block readOps) m u 7 loopWrites ∧ Live u i.val v ∧
      u 23 = J.x p.1 i ∧ u 24 = J.y p.2.1 i ∧ u 25 = J.z p.2.2 i := by
  obtain ⟨wp,ap,ep,hp,p1,p3,p4,p5⟩ := read_bounds i room.high.x room.pe
  obtain ⟨wq,aq,eq,hq,q1,q3,q4,q5⟩ := read_bounds i room.high.y room.qe
  obtain ⟨wr,ar,er,hr,r1,r3,r4,r5⟩ := read_bounds i room.high.z room.re
  have top := room.top
  have wi : addressBits i.val ≤ (W.env 0).width := address_word (by omega)
  have wc : bits ((i.val : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wx := (fits.x p.1 i).trans wide
  have wy := (fits.y p.2.1 i).trans wide
  have wz := (fits.z p.2.2 i).trans wide
  have safe : safeBlock W readOps m := by
    simp [readOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, live.one, live.count, src.xp, src.yp, src.zp,
      ep,eq,er,p1,p3,p4,p5,q1,q3,q4,q5,r1,r3,r4,r5,src.x i,src.y i,src.z i,
      wp,wq,wr,ap,aq,ar,hp,hq,hr,wi,wc,one,wx,wy,wz]
    omega
  have dest : writesIn loopWrites readOps m := by
    simp [readOps, writesIn, Named.Op.lower, Op.writeAddress, mem_loop]
  refine ⟨_, ExactRun.ofBlock _ safe dest, ⟨?_,?_,?_⟩,?_,?_,?_⟩ <;>
    simp [readOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, live.one,
      live.count, live.acc, src.xp, src.yp, src.zp, ep,eq,er,p1,p3,p4,p5,q1,q3,q4,q5,
      r1,r3,r4,r5,src.x i,src.y i,src.z i]

#print axioms pointer_exact
#print axioms read_exact

end CVPRelease.Incumbent
