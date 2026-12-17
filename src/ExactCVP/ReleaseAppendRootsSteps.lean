import ExactCVP.ReleaseAppendRootsCode

/-! # Register arithmetic and physical transfer of one signed word -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.AppendRoots
open CVP.IntegerAveraging
open LayerInit (Source Valid)
open EmitPairs (Trace forward)
open Edge (Log ExactRun loopLog)
open Chunks (Access blockLog indirect)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {W : Window} {m v : Mem} {src dst t d c n base old count left : ℕ}

/-- The core needs just the dimensions, actual table and controller.
In particular it never consults 116, 204, or an unfilled slot. -/
structure Args (n src count base old left : ℕ) (m : Mem) : Prop where
  dim : ∃ d c : ℕ, n = 15*d+c ∧ m 100 = (d : ℤ) ∧ m 101 = (c : ℤ)
  fromReg : m 110 = (src : ℤ)
  actual : m 212 = (count : ℤ)
  baseReg : m 118 = (base : ℤ)
  stored : m 117 = (old : ℤ)
  pending : m 119 = ((left+1 : ℕ) : ℤ)

/-- Independent bit allowances for the controller counters. When n is
zero the number of already stored rows need not fit an address. -/
structure Room (W : Window) (n src count base old left : ℕ) : Prop where
  space : Slice W src (base+old*n) (count*n)
  stride : n ≤ W.hi
  rows : count ≤ W.hi
  stored : old.size ≤ W.width
  pending : (left+1).size ≤ W.width

theorem start_exact (a : Args n src count base old left m)
    (h : Room W n src count base old left) :
    ∃ u, Trace W (block startOps) m u 8 (rg 20 4) (List.replicate 8 none) ∧
      Live (count*n) src (base+old*n) u := by
  obtain ⟨d,c,dim,hd,hc⟩ := a.dim
  have lo := h.space.high
  have sep := h.space.before
  have hi := h.space.last
  have stride := h.stride
  have one : mag 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have factor : mag 15 ≤ (W.env 0).width := address_word (i := 15) (by omega)
  have part : mag (15*(d : ℤ)) ≤ (W.env 0).width := by
    simpa using address_word (w := W) (i := 15*d) (by omega)
  have strideEq : 15*(d : ℤ)+c = (n : ℤ) := by rw [dim]; simp
  have prior : addrBits old ≤ (W.env 0).width := data_word (z := (old : ℤ)) h.stored
  have offset : mag ((old : ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have safe : safeBlock W startOps m := by
    simp [startOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,hd,hc,a.fromReg,a.actual,a.baseReg,a.stored,
      strideEq,one,factor,part,prior,offset,Middle.addrWidth h.rows]
    repeat' apply And.intro
    all_goals first | exact Middle.addrWidth (by omega) | omega
  have put : writesIn (rg 20 4) startOps m := by
    simp [startOps,writesIn,Named.Op.lower,writeAddress]
  refine ⟨_,Trace.ops startOps safe put (by simp [startOps,Named.Op.lower]) rfl rfl,?_⟩
  constructor <;> simp [startOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,
    hd,hc,a.fromReg,a.actual,a.baseReg,a.stored,strideEq]

/-- The per-step write set has just one high address. -/
theorem move_exact {p q j : ℕ} {x : ℤ} (live : Live (j+1) p q m)
    (lo : 256 < q) (hp : p < W.hi) (hq : q < W.hi) (cnt : j+1 ≤ W.hi)
    (read : m p = x) (fit : mag x ≤ W.width) :
    ∃ u, Trace W (block moveOps) m u 5 (insert q (rg 21 4)) (moveLog p q x) ∧
      Live j (p+1) (q+1) u ∧ u q = x := by
  have one : mag 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wc : mag ((j : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word cnt
  have neq (i : ℕ) (hi : i ≤ 24) : i ≠ q := by omega
  have safe : safeBlock W moveOps m := by
    simp [moveOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,live.src,live.dst,live.count,live.one,read,one,wc,data_word fit,
      neq 20 (by decide),neq 21 (by decide),neq 22 (by decide),neq 23 (by decide),
      Middle.addrWidth hp.le,Middle.addrWidth hq.le]
    omega
  have put : writesIn (insert q (rg 21 4)) moveOps m := by
    simp [moveOps,writesIn,Named.Op.lower,writeAddress,eval,Finsupp.update_apply,live.dst]
  have log : blockLog moveOps m = moveLog p q x := by
    simp [moveOps,moveLog,blockLog,Named.Op.lower,instruction,eval,indirect,
      Finsupp.update_apply,live.src,live.dst,read]
  refine ⟨_,Trace.ops moveOps safe put (by simp [moveOps,Named.Op.lower]) log rfl,
    ⟨?_,?_,?_,?_⟩,?_⟩ <;>
    simp [moveOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,live.one,live.src,live.dst,
      live.count,read,neq 20 (by decide),neq 21 (by decide),neq 22 (by decide),neq 23 (by decide),
      (neq 21 (by decide)).symm,(neq 22 (by decide)).symm,(neq 23 (by decide)).symm]

theorem close_exact (room : 256 < W.hi) (rows : count ≤ W.hi)
    (prior : old.size ≤ W.width) (pending : (left+1).size ≤ W.width)
    (one : m 20 = 1) (stored : m 117 = (old : ℤ)) (actual : m 212 = (count : ℤ))
    (remain : m 119 = ((left+1 : ℕ) : ℤ)) :
    ∃ u, Trace W (block closeOps) m u 2 {117,119} [none,none] ∧
      u 117 = ((old+count : ℕ) : ℤ) ∧ u 119 = (left : ℤ) := by
  have wo : addrBits old ≤ (W.env 0).width := data_word (z := (old : ℤ)) prior
  have wl : mag ((left : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact data_word pending
  have wi : mag 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W closeOps m := by
    simp [closeOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,one,stored,actual,remain,wi,wo,wl,Middle.addrWidth rows]
    omega
  have put : writesIn {117,119} closeOps m := by
    simp [closeOps,writesIn,Named.Op.lower,writeAddress]
  refine ⟨_,Trace.ops closeOps safe put (by simp [closeOps,Named.Op.lower]) rfl rfl,?_,?_⟩ <;>
    simp [closeOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,one,stored,actual,remain]

#print axioms start_exact
#print axioms move_exact
#print axioms close_exact

end CVPRelease.AppendRoots
