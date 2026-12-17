import ExactCVP.ReleaseAppendRootsOutput

/-! # Placed paid call and exact bounds on all high reads and writes -/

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
open PeelRAM (answer dest routes firstFree bottom)

variable {a : Source} {B base left old pc k j q : ℕ} {xs : List (Vec a.n)}
  {m v : Mem} {P : Image} {s z y : CPU}
open RouteKeysRAM.Table (bitCount bitCount_eq)

/-- A polynomial in the stride, coefficient width, two counter widths
and an address width (including the caller's PC). -/
def timeRate (n x o r A : ℕ) :=
  (1 + 3*A + Nat.pow (x+o+r+A+3) 2) * (8*n+13)

def charge (count n x old left A : ℕ) :=
  (count+1)*timeRate n x (bitCount old) (bitCount (left+1)) A

noncomputable def timeBound (a : Source) (B old left pc : ℕ) :=
  charge (answer a B).length a.n a.table.coeffBits old left (PeelRAM.address a B pc)

theorem time_formula (a : Source) (B old left pc : ℕ) :
    timeBound a B old left pc =
      ((answer a B).length+1)*timeRate a.n a.table.coeffBits old.size (left+1).size
        (a.n.size+a.j.size+a.u.size+B.size+a.p.size+pc.size+15) := by
  simp only [timeBound,charge,bitCount_eq,PeelRAM.address_eq]

theorem price_le (a : Source) (B old left pc : ℕ) :
    (window a B old left).unit (pc+20) * ticks (words a B) ≤ timeBound a B old left pc := by
  have adr : addrBits (max (firstFree a B) (pc+20)) ≤ PeelRAM.address a B pc :=
    (Nat.size_le_size (max_le_max le_rfl (show pc+20 ≤ pc+944 by omega))).trans
      (PeelRAM.address_le a B pc)
  rw [timeBound,charge,bitCount_eq,bitCount_eq,timeRate,Nat.mul_left_comm]
  apply Nat.mul_le_mul _ (ticks_le ..)
  apply Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 adr) _)
  apply Nat.pow_le_pow_left
  simp only [Window.env,window]
  omega

/-- One actual CPU, including the observed instruction stream and the
exact path for linking to other structured programs. -/
structure Physical (P : Image) (a : Source) (B base left : ℕ)
    (xs : List (Vec a.n)) (s z : CPU) : Prop where
  trace : Trace (window a B xs.length left) program s.mem z.mem (ticks (words a B))
    (footprint a B base xs) (schedule (dest a B) (cursor base xs) (words a B) s.mem)
  returned : Groups.Returned (window a B xs.length left) (s.pc+20) P s program
    (ticks (words a B)) (footprint a B base xs) (Result a B base left xs s.mem) z (ticks (words a B))
  observed : Chunks.Follows P s (schedule (dest a B) (cursor base xs) (words a B) s.mem)
  reads : EmitPairs.LocalSteps P s (ticks (words a B))
  paid : RouteKeysRAM.Paid P s z (ticks (words a B))

theorem placed (o : PeelRAM.Output a B s.mem) (c : Controller base (left+1) xs s.mem)
    (h : RoomFor a B base xs) (live : s.halted = false) (installed : At P s.pc (code s.pc)) :
    ∃ z, Physical P a B base left xs s z := by
  obtain ⟨v,path,out⟩ := collect o c h
  obtain ⟨z,mem,_,on,all⟩ := path.steps s rfl
  subst v
  have go := (all P live installed (s.pc+20) le_rfl).run
  exact ⟨z,path,PeelRAM.certify (Q := Result a B base left xs s.mem)
    path.toExactRun go live installed le_rfl le_rfl out,
    path.observed P s rfl live installed,path.reads P s rfl live installed,
    RouteKeysRAM.paid_of_run go (on live)⟩

namespace Physical

variable (r : Physical P a B base left xs s z)
include r

theorem runs : Runs (window a B xs.length left) program s.mem (ticks (words a B))
    (footprint a B base xs) (fun v => v = z.mem ∧ Result a B base left xs s.mem v) :=
  r.trace.toExactRun.runs ⟨rfl,r.returned.value⟩

theorem time : z.time ≤ s.time + timeBound a B xs.length left s.pc :=
  r.returned.time.trans (Nat.add_le_add_left (price_le ..) _)

/-- A second price bound uses just the live free pointer, the two
controller widths and the source coefficient width. No term needs a
numerical bound on 116 or on previously written coefficients. -/
theorem live_price (o : PeelRAM.Output a B s.mem) (c : Controller base (left+1) xs s.mem) :
    let A := (max (s.mem 115).toNat (s.pc+20)).size
    let width := a.table.coeffBits + (s.mem 117).toNat.size + (s.mem 119).toNat.size
    z.time ≤ s.time + (1 + 3*A + (width+A+3)^2) * (8*((s.mem 212).toNat*a.n)+13) := by
  simp only [o.free,o.count,c.stored,c.remaining,Int.toNat_natCast]
  have cost := r.returned.span.time
  rw [ticks_eq] at cost
  exact cost

theorem resources : LayerInit.Resources P s (ticks (words a B)) (timeBound a B xs.length left s.pc) :=
  LayerInit.resources r.returned.span.run r.time

theorem saved (hj : j ≤ ticks (words a B)) (hy : y ∈ (execute P j s).support) :
    SameOutside (footprint a B base xs) s.mem y.mem :=
  r.returned.writes.frame j hj y hy

theorem high (hj : j ≤ ticks (words a B)) (hy : y ∈ (execute P j s).support) (hi : 256 < q)
    (apart : q < cursor base xs ∨ cursor base (xs++answer a B) ≤ q) : y.mem q = s.mem q := by
  rw [cursor_append] at apart
  exact outside (r.saved hj hy) hi apart

theorem registers (hj : j ≤ ticks (words a B)) (hy : y ∈ (execute P j s).support)
    (lo : 25 ≤ q) (hi : q < 256) (len : q ≠ 117) (rem : q ≠ 119) : y.mem q = s.mem q :=
  bank (r.returned.value.controller.high.trans_le (Nat.le_add_right ..)) (r.saved hj hy)
    hi (.inr lo) len rem

/-- This covers all high operands fetched by the RAM, including address
indirections. Each read is strictly within the used part of the peel result. -/
theorem read_bounds (hj : j < ticks (words a B)) (hy : y ∈ (execute P j s).support)
    {op : LinftySVP.Algorithm.Instr} (fetch : P[y.pc]? = some op) (hq : q ∈ Burst.readCells y.mem op)
    (hi : 256 < q) :
    ∃ i < (answer a B).length*a.n, q = dest a B+i ∧ y.mem q = s.mem q := by
  obtain ⟨_,op',h',localRead⟩ := r.reads j hj y hy
  obtain rfl := Option.some.inj (h'.symm.trans fetch)
  have lt := hj.trans_eq r.trace.length.symm
  have obs := r.observed j lt y hy
  rw [fetch,localRead q hq hi] at obs
  have member : Access.read q (y.mem q) ∈
      (schedule (dest a B) (cursor base xs) (words a B) s.mem).filterMap id :=
    List.mem_filterMap.mpr ⟨_,List.getElem_mem lt,obs.symm⟩
  rw [order] at member
  obtain ⟨i,_,hit⟩ := List.mem_flatMap.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false,Access.read.injEq,
    reduceCtorEq] at hit
  exact ⟨i.val,i.isLt,hit.1,hit.2.trans (congrArg s.mem hit.1.symm)⟩

end Physical

#print axioms Physical.saved
#print axioms timeRate
#print axioms charge
#print axioms time_formula
#print axioms price_le
#print axioms placed
#print axioms Physical.runs
#print axioms Physical.time
#print axioms Physical.live_price
#print axioms Physical.resources
#print axioms Physical.high
#print axioms Physical.registers
#print axioms Physical.read_bounds

end CVPRelease.AppendRoots
