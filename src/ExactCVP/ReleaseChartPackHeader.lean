import ExactCVP.ReleaseChartPackScan

/-! # Physical descriptors for the shared variance pass -/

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

open CacheRAM (targets diagonals predecessors denominator)

def sourceOps : Ops :=
  [.add r[201] r[212] r[153], .add r[200] r[201] r[153],
   .add r[203] r[200] r[153], .load r[203] r[203]]
def destOps : Ops :=
  [.add r[202] r[211] r[156], .add r[252] r[202] r[156],
   .add r[251] r[156] r[216], .add r[226] r[154] r[216]]
def header : Text := .seq (block sourceOps)
  (.seq (block destOps) (block LeafPorts.precisionOps))
def sourceRegs : Finset ℕ := {200,201,203}
def destRegs : Finset ℕ := {202,252,251,226}
def headerRegs := sourceRegs ∪ (destRegs ∪ {255})

theorem source_run (h : Moved a C s) (cache : CacheRAM.Materialized a.g C s)
    (rank : s 153 = ((15*d+r : ℕ) : ℤ)) :
    Runs (a.window C) (block sourceOps) s 4 sourceRegs (fun u =>
      u 200 = (a.bases.d : ℤ) ∧ u 201 = (a.bases.e : ℤ) ∧ u 203 = C.denominator) := by
  let l := 15*d+r
  let W := a.window C
  have room : 256 < W.hi := (a.layout C).room
  have endD : denominator a.g l < W.hi := a.limit.trans_le (by
    have := a.space C
    change a.F ≤ (a.window C).hi
    omega)
  have read : s (denominator a.g l) = C.denominator := cache.den
  have addr (i : ℕ) (b : i ≤ denominator a.g l) : bits (i : ℤ) ≤ (W.env 0).width :=
    address_word (b.trans endD.le)
  have wt := addr (targets a.g l) (by unfold denominator predecessors diagonals; omega)
  have we := addr (diagonals a.g l) (by unfold denominator predecessors; omega)
  have wp := addr (predecessors a.g l) (by unfold denominator; omega)
  have wd := addr _ le_rfl
  have wn := addr l (by unfold denominator; omega)
  have g : s 212 = (targets a.g l : ℤ) := h.base
  have n : s 153 = (l : ℤ) := rank
  have high := a.high
  have z : (((targets a.g l : ℤ)+l+l+l)).toNat = denominator a.g l := by
    unfold denominator predecessors diagonals
    omega
  have hi : 257 < denominator a.g l := by unfold denominator predecessors diagonals targets; omega
  have fit : bits C.denominator ≤ (W.env 0).width := (small C).scale.trans (a.cacheWide C)
  have safe : safeBlock W sourceOps s := by
    simp [sourceOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,g,n,z,read,fit,
      show denominator a.g l ≠ 201 by omega,show denominator a.g l ≠ 200 by omega,
      show denominator a.g l ≠ 203 by omega]
    simp [denominator,predecessors,diagonals] at wt we wp wd wn
    omega
  have wr : writesIn sourceRegs sourceOps s := by
    simp [sourceRegs,sourceOps,writesIn,Named.Op.lower,writeAddress]
  refine Runs.block _ safe wr ⟨?_,?_,?_⟩
  · change _ = (predecessors a.g l : ℤ)
    simp [sourceOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,g,n,predecessors,diagonals]
  · change _ = (diagonals a.g l : ℤ)
    simp [sourceOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,g,n,diagonals]
  · simp [sourceOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,g,n,z,read,
      show denominator a.g l ≠ 201 by omega,show denominator a.g l ≠ 200 by omega,
      show denominator a.g l ≠ 203 by omega]

theorem dest_run (a : Plan d r c) (C : Cache (15*d+r))
    (dst : s 211 = (a.target : ℤ)) (zero : s 216 = 0)
    (cut : s 156 = (c : ℤ)) (orig : s 154 = (a.nOrig : ℤ)) :
    Runs (a.window C) (block destOps) s 4 destRegs (fun u =>
      u 202 = (a.delta : ℤ) ∧ u 252 = (a.pairs : ℤ) ∧
      u 251 = (c : ℤ) ∧ u 226 = (a.nOrig : ℤ)) := by
  have room := (a.layout C).room
  have top := a.top C
  unfold Plan.next Plan.pairs Plan.delta at top
  have b := CenterRAM.addrWord (W:=a.window C) (show a.target ≤ (a.window C).hi by omega)
  have k := CenterRAM.addrWord (W:=a.window C) (a.layout C).cut
  have w : addressBits a.nOrig ≤ ((a.window C).env 0).width :=
    (Setup.size_self _).trans (by simp only [Window.env,Plan.window]; omega)
  have dt : bits ((a.target : ℤ)+c) ≤ ((a.window C).env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  refine Runs.block destOps ?_ ?_ ⟨?_,?_,?_,?_⟩
  · simp [destOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,dst,zero,cut,orig]
    omega
  · simp [destOps,destRegs,writesIn,Named.Op.lower,writeAddress]
  all_goals simp [destOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,dst,zero,cut,orig,
    Plan.pairs,Plan.delta]

structure Header (a : Plan d r c) (C : Cache (15*d+r)) (u : Memory) : Prop where
  dp : u 200 = (a.bases.d : ℤ)
  ep : u 201 = (a.bases.e : ℤ)
  scale : u 203 = C.denominator
  diag : u 202 = (a.delta : ℤ)
  dst : u 252 = (a.pairs : ℤ)
  cut : u 251 = (c : ℤ)
  prec : u 255 = (a.precision : ℤ)

theorem header_run (h : Moved a C s) (cache : CacheRAM.Materialized a.g C s)
    (rank : s 153 = ((15*d+r : ℕ) : ℤ)) (cut : s 156 = (c : ℤ))
    (orig : s 154 = (a.nOrig : ℤ)) :
    Runs (a.window C) header s (4+(4+2)) headerRegs (Header a C) := by
  apply (source_run h cache rank).seq
  rintro v f ⟨dp,ep,scale⟩
  apply (dest_run a C ((f _ (by decide)).trans h.dest) ((f _ (by decide)).trans h.zero)
    ((f _ (by decide)).trans cut) ((f _ (by decide)).trans orig)).seq
  rintro w g ⟨delta,dst,num,n⟩
  have wide : 3*a.nOrig.size ≤ (a.window C).width := by
    have := Setup.size_self a.nOrig
    simp only [Plan.window]
    omega
  apply (CacheLeaf.precision_runs (a.layout C).room wide n).result
  intro u r prec
  have fr := frame_union_trans g r
  exact ⟨(fr _ (by decide)).trans dp,(fr _ (by decide)).trans ep,(fr _ (by decide)).trans scale,
    (r _ (by decide)).trans delta,(r _ (by decide)).trans dst,(r _ (by decide)).trans num,prec⟩

#print axioms header
#print axioms header_run

end CVPRelease.ChartPack
