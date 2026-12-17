import ExactCVP.ReleaseLayerInitFill

/-!
# The four straight-line blocks

Every operand is established at its use. In particular N need not be an
address, and the products for the output allocations may be zero.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm renaming Memory → Mem, bits → mag, addressBits → addrBits

namespace CVPRelease.LayerInit
open EmitPairs (Trace)
open RouteKeysRAM (addressWidth)
open Pilot.B (sortWord)

/-- Exact execution of a fragment containing only direct accesses. -/
def Direct (W : Window) (b : Text) (m : Mem) (k : ℕ) (E : Finset ℕ) (post : Mem → Prop) :=
  ∃ v, Trace W b m v k E (List.replicate k none) ∧ post v

variable {W : Window} {m v : Mem} {p n u B c t z : ℕ} {a : Source}

theorem direct_block {E : Finset ℕ} {post : Mem → Prop} (os : Ops)
    (det : ∀ op ∈ os, ∀ i, op.lower bank 0 ≠ .fairBit i)
    (log : Chunks.blockLog os m = List.replicate os.length none)
    (safe : safeBlock W os m) (put : writesIn E os m) (done : post (evalBlock os m)) :
    Direct W (block os) m os.length E post :=
  ⟨_,Trace.ops os safe put det log (List.length_replicate ..),done⟩

structure Shape (a : Source) (v : Mem) : Prop where
  zero : v 20 = 0
  one : v 21 = 1
  count : v 22 = a.u
  stride : v 24 = a.n
  tmp : v 107 = a.p
  divisor : v 112 = ((2*a.N : ℕ) : ℤ)

theorem shape_exact (room : 256 < W.hi) (endp : a.p+a.n+4*a.u ≤ W.hi)
    (width : (2*a.N).size ≤ W.width) (h : Input a m) :
    Direct W (block shapeOps) m 8 shapeRegs (Shape a) := by
  unfold Source.n at endp
  have wn : addrBits a.N ≤ (W.env 0).width :=
    data_word (w := W) (z := (a.N : ℤ)) ((Nat.size_le_size (show a.N ≤ 2*a.N by omega)).trans width)
  have wd := addressWidth (W := W) (p := a.d) (by omega)
  have wm := addressWidth (W := W) (p := a.m) (by omega)
  have wu := addressWidth (W := W) (p := a.u) (by omega)
  have wp := addressWidth (W := W) (p := a.p) (by omega)
  have scale := address_word (w := W) (i := 15*a.d) (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat] at scale
  have zero : mag 0 ≤ (W.env 0).width := Nat.zero_le _
  have one : mag 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have amt : mag 15 ≤ (W.env 0).width := address_word (i := 15) (by omega)
  refine direct_block shapeOps (by simp [shapeOps,Named.Op.lower]) rfl ?_ ?_ ?_
  · simp [shapeOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,h.dim,h.cols,h.rows,h.free,h.groups,wd,wm,wu,wp,wn,scale,zero,one,amt]
    omega
  · simp [shapeOps,writesIn,Named.Op.lower,writeAddress,shapeRegs]
  · constructor <;> simp [shapeOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,
      h.dim,h.cols,h.rows,h.free,h.groups,Source.n,two_mul]

structure Bases (p n u : ℕ) (v : Mem) : Prop where
  keys : v 108 = ((p+n : ℕ) : ℤ)
  flags : v 109 = ((p+n+u : ℕ) : ℤ)
  ids : v 201 = ((p+n+u+u : ℕ) : ℤ)
  home : v 207 = ((p+n+u+u+u : ℕ) : ℤ)
  hits : v 209 = ((p+n+u+u+u+u : ℕ) : ℤ)

theorem base_exact (room : 256 < W.hi) (endp : p+n+4*u ≤ W.hi)
    (ptr : m 107 = (p : ℤ)) (stride : m 24 = (n : ℤ)) (rows : m 103 = (u : ℤ)) :
    Direct W (block baseOps) m 5 baseRegs (Bases p n u) := by
  refine direct_block baseOps (by simp [baseOps,Named.Op.lower]) rfl ?_ ?_ ?_
  · simp [baseOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,ptr,stride,rows]
    repeat' apply And.intro
    all_goals first | exact sortWord (by omega) (by omega) | exact address_word (by omega) | omega
  · simp [baseOps,writesIn,Named.Op.lower,writeAddress,baseRegs]
  · constructor <;> simp [baseOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,
      ptr,stride,rows]

def Capacity (c t : ℕ) (v : Mem) := v 25 = (c : ℤ) ∧ v 26 = (t : ℤ)

theorem middle_cap (room : 256 < W.hi) (count : u ≤ W.hi)
    (rows : m 103 = (u : ℤ)) (zero : m 20 = 0) :
    Direct W (block middleOps) m 3 capRegs (Capacity u (2*u)) := by
  refine direct_block middleOps (by simp [middleOps,Named.Op.lower]) rfl ?_ ?_ ?_
  · simp [middleOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,rows,zero,addressWidth count]
    repeat' apply And.intro
    all_goals first | exact sortWord (by omega) (by omega) | omega
  · simp [middleOps,writesIn,Named.Op.lower,writeAddress,capRegs]
  · simp [Capacity,middleOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,rows,zero]

theorem root_cap (room : 256 < W.hi) (count : u ≤ W.hi) (cap : B ≤ W.hi)
    (rows : m 103 = (u : ℤ)) (quota : m 204 = (B : ℤ)) (zero : m 20 = 0) :
    Direct W (block rootOps) m 3 capRegs (Capacity B (4*u)) := by
  refine direct_block rootOps (by simp [rootOps,Named.Op.lower]) rfl ?_ ?_ ?_
  · simp [rootOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,rows,quota,zero,addressWidth count,addressWidth cap]
    repeat' apply And.intro
    all_goals first | exact sortWord (by omega) (by omega) | omega
  · simp [rootOps,writesIn,Named.Op.lower,writeAddress,capRegs]
  · simp [Capacity,rootOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,rows,quota,zero]

structure Outputs (z n c t : ℕ) (v : Mem) : Prop where
  temp : v 221 = ((z+3*c : ℕ) : ℤ)
  outX : v 110 = ((z+3*c+t : ℕ) : ℤ)
  outR : v 111 = ((z+3*c+t+c*n : ℕ) : ℤ)
  stop : v 115 = ((z+3*c+t+c*n+c : ℕ) : ℤ)

theorem output_exact (room : 256 < W.hi) (dim : n ≤ W.hi)
    (endp : z+3*c+t+c*n+c ≤ W.hi) (hits : m 209 = (z : ℤ))
    (stride : m 24 = (n : ℤ)) (cap : Capacity c t m) :
    Direct W (block outputOps) m 7 outRegs (Outputs z n c t) := by
  have product : mag ((c : ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have wp : mag ((z : ℤ)+3*c+t+c*n) ≤ (W.env 0).width := by
    have := address_word (w := W) (i := z+3*c+t+c*n) (by omega)
    simpa using this
  refine direct_block outputOps (by simp [outputOps,Named.Op.lower]) rfl ?_ ?_ ?_
  · simp [outputOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,hits,stride,cap.1,cap.2,product,wp,addressWidth dim]
    repeat' apply And.intro
    all_goals first | exact sortWord (by omega) (by omega) | exact address_word (by omega) | omega
  · simp [outputOps,writesIn,Named.Op.lower,writeAddress,outRegs]
  · constructor <;> simp [outputOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,
      hits,stride,cap.1,cap.2]

end CVPRelease.LayerInit
