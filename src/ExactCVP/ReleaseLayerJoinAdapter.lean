import ExactCVP.ReleaseLayerJoinFrame

/-!
# The paid register adapter

The exact block proofs read only declared operands. In particular 210–218
need no initial values, even when the route table or the hit list is empty.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm renaming Memory → Mem, bits → mag, addressBits → addrBits

namespace CVPRelease.LayerJoin
open RouteKeysRAM (Table addressWidth)
open Slots (Exact)

variable {W : Window} {a : Table} {p : Buffers} {N B h c t : ℕ} {m : Mem}

theorem save_exact (room : 256 < W.hi) (cap : B ≤ W.hi) (quota : m 204 = (B : ℤ)) :
    Exact W (block saveOps) m 2 {219} (fun v => v 219 = (B : ℤ)) := by
  have zero : mag 0 ≤ (W.env 0).width := Nat.zero_le _
  apply Exact.block
  · simp [saveOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,quota,zero,addressWidth cap]
    omega
  · simp [saveOps,writesIn,Named.Op.lower,writeAddress]
  · simp [saveOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,quota]

theorem middleCount_exact (room : 256 < W.hi) (bound : h ≤ W.hi) (count : m 22 = (h : ℤ)) :
    Exact W (block middleCount) m 2 {212} (fun v => v 212 = (h : ℤ)) := by
  have zero : mag 0 ≤ (W.env 0).width := Nat.zero_le _
  apply Exact.block
  · simp [middleCount,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,count,zero,addressWidth bound]
    omega
  · simp [middleCount,writesIn,Named.Op.lower,writeAddress]
  · simp [middleCount,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,count]

theorem rootCount_exact (room : 256 < W.hi) (cap : B ≤ W.hi) (used : h ≤ B)
    (saved : m 219 = (B : ℤ)) (left : m 204 = ((B-h : ℕ) : ℤ)) :
    Exact W (block rootCount) m 1 {212} (fun v => v 212 = (h : ℤ)) := by
  have rem := addressWidth (W := W) (p := B-h) (by omega)
  apply Exact.block
  · simp [rootCount,safeBlock,safeOp,Named.Op.lower,instruction,operands,memoryAddresses,
      saved,left,addressWidth cap,rem]
    omega
  · simp [rootCount,writesIn,Named.Op.lower,writeAddress]
  · simp [rootCount,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,saved,left,
      Int.ofNat_sub used]

theorem shape_exact (l : RouteKeysRAM.Layout a W) (input : RouteKeysRAM.Input a m) :
    Exact W (block shapeOps) m 5 (rg 210 2) (fun v =>
      v 210 = (a.u : ℤ) ∧ v 211 = (a.n : ℤ)) := by
  have room := l.room
  have top := l.dim
  unfold Table.n at top
  have wd := addressWidth (W := W) (p := a.d) (by omega)
  have wm := addressWidth (W := W) (p := a.m) (by omega)
  have mul := address_word (w := W) (i := 15*a.d) (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat] at mul
  have zero : mag 0 ≤ (W.env 0).width := Nat.zero_le _
  have amt : mag 15 ≤ (W.env 0).width := address_word (i := 15) (by omega)
  apply Exact.block
  · simp [shapeOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,input.rows,input.dim,input.cols,addressWidth l.count,wd,wm,mul,zero,amt]
    omega
  · simp [shapeOps,writesIn,Named.Op.lower,writeAddress]
  · simp [shapeOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,input.rows,input.dim,
      input.cols,Table.n]

theorem pointers_exact (l : Space W a p N c t) (input : RouteKeysRAM.Input a m)
    (desc : Descriptors p N m) (size : m 210 = (a.u : ℤ)) (dim : m 211 = (a.n : ℤ))
    (num : m 212 = (h : ℤ)) :
    Exact W (block pointerOps) m 7 argRegs (EmitPairs.Args (p.emit a) a.u a.n h (2*N)) := by
  have room := l.keys.room
  have x := addressWidth (W := W) (p := a.src) ((Nat.le_add_right ..).trans l.keys.srcEnd)
  have r := addressWidth (W := W) (p := a.paths) ((Nat.le_add_right ..).trans l.keys.pathsEnd)
  have hitsPtr := addressWidth (W := W) (p := p.hits) ((Nat.le_add_right ..).trans l.emit.hitsEnd)
  have y := addressWidth (W := W) (p := p.newX) ((Nat.le_add_right ..).trans l.emit.outXEnd)
  have s := addressWidth (W := W) (p := p.newR) ((Nat.le_add_right ..).trans l.emit.outREnd)
  have div : mag (2*(N : ℤ)) ≤ (W.env 0).width := by
    rw [← Nat.cast_ofNat (R := ℤ) (n := 2), ← Nat.cast_mul]
    exact data_word l.divFit
  have zero : mag 0 ≤ (W.env 0).width := Nat.zero_le _
  apply Exact.block
  · simp [pointerOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,input.src,input.paths,desc.hits,desc.divisor,desc.outX,desc.outR,
      zero,x,r,hitsPtr,div,y,s]
    omega
  · simp [pointerOps,writesIn,Named.Op.lower,writeAddress,argRegs]
  · constructor <;> simp [pointerOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,
      input.src,input.paths,desc.hits,desc.divisor,desc.outX,desc.outR,size,dim,num,Buffers.emit]

theorem arguments_exact (l : Space W a p N c t) (input : RouteKeysRAM.Input a m)
    (desc : Descriptors p N m) (num : m 212 = (h : ℤ)) :
    Exact W arguments m 12 argRegs (EmitPairs.Args (p.emit a) a.u a.n h (2*N)) := by
  have sub : rg 210 2 ⊆ argRegs := by decide
  refine (shape_exact l.keys input).seq (j := 7) sub ?_
  rintro v fr ⟨size,dim⟩
  have kept := (args_free l.keys).keep (fr.mono sub)
  exact pointers_exact l (kept.input input) (kept.args desc) size dim ((fr _ (by decide)).trans num)

/-- A common final twelve instructions for both conventions for the count. -/
theorem adapt_exact {ops : Ops} {k : ℕ} (l : Space W a p N c t)
    (input : RouteKeysRAM.Input a m) (desc : Descriptors p N m)
    (read : Exact W (block ops) m k {212} (fun v => v 212 = (h : ℤ))) :
    Exact W (.seq (block ops) arguments) m (k+12) argRegs
      (EmitPairs.Args (p.emit a) a.u a.n h (2*N)) := by
  have sub : ({212} : Finset ℕ) ⊆ argRegs := by decide
  refine read.seq sub ?_
  intro v fr num
  have kept := (args_free l.keys).keep (fr.mono sub)
  exact arguments_exact l (kept.input input) (kept.args desc) num

theorem adapter_exact (l : MiddleSpace W a p N) (input : RouteKeysRAM.Input a m)
    (desc : Descriptors p N m) (count : m 22 = ((hits a).length : ℤ)) :
    Exact W adapter m 14 argRegs (EmitPairs.Args (p.emit a) a.u a.n (hits a).length (2*N)) :=
  adapt_exact l.toSpace input desc
    (middleCount_exact l.keys.room ((hits_le a).trans l.keys.count) count)

theorem rootAdapter_exact (l : RootSpace W a p N B) (input : RouteKeysRAM.Input a m)
    (desc : Descriptors p N m) (saved : m 219 = (B : ℤ))
    (quota : m 204 = ((B-(topHits a B).length : ℕ) : ℤ)) :
    Exact W rootAdapter m 13 argRegs
      (EmitPairs.Args (p.emit a) a.u a.n (topHits a B).length (2*N)) :=
  adapt_exact l.toSpace input desc
    (rootCount_exact l.keys.room l.scan.quota (topHits_le a B) saved quota)

end CVPRelease.LayerJoin
