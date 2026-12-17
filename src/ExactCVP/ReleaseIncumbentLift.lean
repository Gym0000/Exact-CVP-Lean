import ExactCVP.ReleaseIncumbentABI

/-! # Clamping before row addressing -/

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

open CVP.BlockSearch (blocks)

/-- The unchecked raw sum can be larger than either the length or the
side. Two extra address bits suffice through the signed comparison. -/
theorem axis_exact (n gr i dst : Fin 256) (hn : 100 ≤ n.val) (hi : 100 ≤ i.val)
    (lo : 30 ≤ dst.val) (up : dst.val ≤ 32)
    (ha : 0 < a) (ht : 0 < T) (k : Fin (blocks a T)) (j : Fin T)
    (room : 256 < W.hi) (al : a ≤ W.hi) (tl : T ≤ W.hi)
    (len : m n.val = (a : ℤ)) (side : m 134 = (T : ℤ))
    (group : m gr.val = (k.val : ℤ)) (off : m i.val = (j.val : ℤ)) :
    ∃ u, ExactRun W (axis n gr i dst) m u 8 {20,dst.val,256} ∧
      u dst.val = ((Split.index ha k j).val : ℤ) := by
  have start := Chunks.start_lt ha ht k
  have bnd := (Chunks.block_count_bounds ha ht).2
  have n20 : n.val ≠ 20 := by omega
  have i20 : i.val ≠ 20 := by omega
  have nd : n.val ≠ dst.val := by omega
  have d20 : dst.val ≠ 20 := by omega
  have d256 : dst.val ≠ 256 := by omega
  have bitsHi (v : ℕ) (h : v ≤ W.hi) : bits (v : ℤ) ≤ addressBits W.hi := Nat.size_le_size h
  have prod : bits ((k.val : ℤ) * T) ≤ addressBits W.hi := by
    rw [← Nat.cast_mul]
    exact bitsHi _ (by omega)
  have last : (a : ℤ)-1 = ((a-1 : ℕ) : ℤ) := by omega
  have sub : bits ((a : ℤ)-1) ≤ addressBits W.hi := by rw [last]; exact bitsHi _ (by omega)
  have raw := bits_add_bound _ _ prod (bitsHi j.val (by omega))
  have test := bits_sub_bound _ _ raw (sub.trans (Nat.le_succ _))
  have space : addressBits W.hi + 2 ≤ (W.env 0).width := by
    simp only [Window.env, Nat.max_zero]
    omega
  have wa : addressBits a ≤ (W.env 0).width := address_word al
  have wk : addressBits k.val ≤ (W.env 0).width := address_word (by omega)
  have wj : addressBits j.val ≤ (W.env 0).width := address_word (by omega)
  have wt : addressBits T ≤ (W.env 0).width := address_word tl
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W (rawOps n gr i dst) m := by
    simp [rawOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, n20, i20, nd, d20,
      len, side, group, off, wa, wk, wj, wt, one]
    omega
  have wr : writesIn {20,dst.val,256} (rawOps n gr i dst) m := by
    simp [rawOps, writesIn, Named.Op.lower, Op.writeAddress]
  let s := evalBlock (rawOps n gr i dst) m
  have init : ExactRun W (block (rawOps n gr i dst)) m s 5 {20,dst.val,256} :=
    ExactRun.ofBlock _ safe wr
  have chk : s 20 = (k.val : ℤ)*T + j.val - (a-1 : ℤ) := by
    simp [s, rawOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      n20, i20, nd, d20, len, side, group, off]
  have wide : bits (s 20) ≤ (W.env 0).width := chk.symm ▸ test.trans space
  have ident : ((Split.index ha k j).val : ℤ) = ↑(min (k.val*T+j.val) (a-1)) := rfl
  by_cases on : 0 < s 20
  · have length : s n.val = (a : ℤ) := (init.frame _ (by simp; omega)).trans len
    have oks : safeBlock W (lastOps n dst) s := by
      simp [lastOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
        memoryAddresses, operands, Finsupp.update_apply, n20, length, wa, one]
      omega
    have wrs : writesIn {20,dst.val,256} (lastOps n dst) s := by
      simp [lastOps, writesIn, Named.Op.lower, Op.writeAddress]
    have take := positive (r := r[20]) (no := .skip) (ExactRun.ofBlock _ oks wrs) on room wide
    refine ⟨_, init.seq take, ?_⟩
    rw [← Nat.cast_mul] at chk
    rw [ident, min_eq_right (by omega)]
    simp [lastOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, n20, length, last]
  · have old : s dst.val = (k.val : ℤ)*T + j.val := by
      simp [s, rawOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
        i20, d20, side, group, off]
    have keep := nonpositive (r := r[20]) (yes := block (lastOps n dst))
      (skip_exact W {20,dst.val,256} s) on room wide (by simp)
    refine ⟨_, init.seq keep, ?_⟩
    rw [← Nat.cast_mul] at chk
    rw [ident, min_eq_left (by omega)]
    simp [Finsupp.update_apply, d256, old]

structure Lifted (p : TripleIndex a b c) (m : Memory) : Prop where
  x : m 30 = (p.1.val : ℤ)
  y : m 31 = (p.2.1.val : ℤ)
  z : m 32 = (p.2.2.val : ℤ)

theorem Lifted.keep (h : Lifted p m) (fr : SameOutside work m u) : Lifted p u :=
  ⟨(fr 30 (by decide)).trans h.x, (fr 31 (by decide)).trans h.y, (fr 32 (by decide)).trans h.z⟩

theorem lift_exact (J : Split.IntInput a b c d) (ht : 0 < T) (t : Coord T)
    (lay : Layout W a b c d T X Y Z w) (args : Args d X Y Z g m)
    (ans : BlockABI.Result m (some t)) :
    ∃ u, ExactRun W liftText m u 24 scratch ∧ Lifted ((J.search ht).lift g t) u := by
  obtain ⟨_,x,y,z⟩ := ans
  obtain ⟨l,px,hx⟩ := axis_exact r[130] r[138] r[251] r[30] (by decide) (by decide)
    (by decide) (by decide) J.ha ht g.1 t.1 lay.room lay.al lay.tl args.aLen args.side args.gx x
  have left := px.enlarge (F := scratch) (by decide)
  have al := args.keep (left.frame.mono scratch_sub)
  obtain ⟨r,py,hy⟩ := axis_exact r[131] r[139] r[252] r[31] (by decide) (by decide)
    (by decide) (by decide) J.hb ht g.2.1 t.2.1 lay.room lay.bl lay.tl al.bLen al.side al.gy
    ((px.frame 252 (by decide)).trans y)
  have mid := py.enlarge (F := scratch) (by decide)
  have ar := al.keep (mid.frame.mono scratch_sub)
  obtain ⟨s,pz,hz⟩ := axis_exact r[132] r[140] r[253] r[32] (by decide) (by decide)
    (by decide) (by decide) J.hc ht g.2.2 t.2.2 lay.room lay.cl lay.tl ar.cLen ar.side ar.gz
    ((py.frame 253 (by decide)).trans ((px.frame 253 (by decide)).trans z))
  have right := pz.enlarge (F := scratch) (by decide)
  exact ⟨s, left.seq (mid.seq right),
    (pz.frame 30 (by decide)).trans ((py.frame 30 (by decide)).trans hx),
    (pz.frame 31 (by decide)).trans hy, hz⟩

#print axioms axis_exact
#print axioms lift_exact

end CVPRelease.Incumbent
