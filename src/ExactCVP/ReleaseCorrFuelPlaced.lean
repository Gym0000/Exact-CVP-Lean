import ExactCVP.ReleaseCorrFuelPaid

/-! # Closed bounds for the standalone program -/

namespace CVPRelease.CorrFuel

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add Instr)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

open GridRAM (Regular)
open DenomRAM (addrLen)

variable {m n p d x y g w b e k j : ℕ} {s u : Memory} {A : Basis m n} {q : ℚ}
  {P : Program} {v z : State}

theorem regular : Regular text := by
  have a : Regular commonText := ⟨fun _ => rfl, rfl⟩
  have b : Regular quotientText := ⟨fun _ => rfl, rfl⟩
  have c : Regular (measure r[131] r[222]) := ⟨fun _ => rfl, rfl⟩
  have f : Regular (block finish) := ⟨fun _ => rfl, rfl⟩
  exact ((a.seq b).seq c).seq f

/-- An arithmetic bit allowance, an address bit allowance and a tick bound. -/
def charge (B a K : ℕ) := (1 + 3*a + (B+a+3)*(B+a+3)) * K

theorem Paid.bound {W : Window} {t : Text} {E : Finset ℕ} {B a K : ℕ}
    (h : Paid W t E P v z k) (word : W.width ≤ B)
    (addr : addrLen (max W.hi (v.pc+(lowered t).size)) ≤ a) (cost : k ≤ K) :
    z.time ≤ v.time + charge B a K := by
  apply h.clock.trans
  rw [GridRAM.charge_eq]
  dsimp only [GridRAM.charge, charge]
  gcongr

def timeBudget (m n g e b r c : ℕ) :=
  charge (width m n g e b) (r+3*(m*n)+c+106) (ticks m n g e b)

theorem ticks_mono (h : g ≤ w) :
    ticks m n g e b ≤ ticks m n w e b := by
  rw [ticks_eq,ticks_eq]
  gcongr

theorem polynomial (h : Paid (window m n g p e b) text writes P v z k)
    (cost : k ≤ ticks m n g e b) (fit : g ≤ w) :
    z.time ≤ v.time + timeBudget m n w e b (addrLen p) (addrLen v.pc) := by
  apply h.bound _ _ (cost.trans (ticks_mono fit))
  · change width m n g e b ≤ _
    unfold width
    gcongr
  · rw [text_size]
    change addrLen (max (p+2+3*(m*n)) (v.pc+102)) ≤ _
    rw [Nat.add_assoc p]
    have := GridRAM.addr_max (p+(2+3*(m*n))) (v.pc+102)
    have := GridRAM.addr_plus p (2+3*(m*n))
    have := GridRAM.addr_plus v.pc 102
    omega

def inputLength (A : Basis m n) := (CVPBase.Encoding.encode (GridRAM.fields A)).length

/-- Expose hypotheses of the positive squared-value interface as two
positive words. Neither coprimality nor a magnitude certificate is needed. -/
structure Placed (A : Basis m n) (p d x y : ℕ) (q : ℚ) (P : Program)
    (v z : State) (k : ℕ) : Prop where
  paid : Paid (window m n (Grid.entryBits A) p d.size (x.size+y.size)) text writes P v z k
  cost : k ≤ ticks m n (Grid.entryBits A) d.size (x.size+y.size)
  result : Result A d q z.mem
  input : Args m n p d x y z.mem
  data : WordsAt z.mem p (Spec.basisFields A)
  transfers : ∃ log : Edge.Log, log.length = k ∧ Chunks.Follows P v log ∧
    log.filterMap id = reads p A

namespace Placed

variable (h : Placed A p d x y q P v z k)
include h

theorem pc : z.pc = v.pc+102 := by rw [h.paid.pc, text_size]

theorem time : z.time ≤ v.time +
    timeBudget m n (inputLength A) d.size (x.size+y.size) (addrLen p) (addrLen v.pc) :=
  polynomial h.paid h.cost (GridRAM.intrinsic A)

theorem prefix_safe : TapeRAM.PrefixSafe P v k
    (timeBudget m n (inputLength A) d.size (x.size+y.size) (addrLen p) (addrLen v.pc)) writes :=
  h.paid.safe h.time

theorem preserved (le : j ≤ k) {a : State} (ha : a ∈ (run P j v).support) :
    Kept v.mem a.mem := kept (h.paid.written.frame j le a ha)

end Placed

/-- Choose the final memory and duration once, before the host program,
initial PC, clock and peak. The same witness certifies every placement. -/
theorem release (src : 257 < p) (args : Args m n p d x y s)
    (data : WordsAt s p (Spec.basisFields A)) (hy : 0 < y) (val : (x : ℚ) / y = q) :
    let g := Grid.entryBits A
    let b := x.size + y.size
    let W := window m n g p d.size b
    let K := ticks m n g d.size b
    Runs W text s K writes (Result A d q) ∧
    ∃ u k, Steps W text s u k ∧ k ≤ K ∧ PrefixIn text s k writes ∧
      SameOutside writes s u ∧ Kept s u ∧ Result A d q u ∧
      ∀ (P : Program) (v : State), v.mem = s → v.halted = false → At P v.pc (code v.pc) →
        ∃ z, z.mem = u ∧ Placed A p d x y q P v z k ∧
          run P k v = PMF.pure z ∧ z.pc = v.pc+102 ∧ z.halted = false ∧
          z.mem 126 = (CleanList.cap A d q : ℤ) ∧ DenomRAM.Billed P v z k ∧
          z.time ≤ v.time + timeBudget m n (inputLength A) d.size b (addrLen p) (addrLen v.pc) ∧
          TapeRAM.PrefixSafe P v k
            (timeBudget m n (inputLength A) d.size b (addrLen p) (addrLen v.pc)) writes ∧
          (∀ j ≤ k, ∀ a ∈ (run P j v).support, Kept v.mem a.mem) ∧
          ∀ fuel, run P (k+fuel) v = run P fuel z := by
  intro g b W K
  obtain ⟨u,log,trace,cost,out,obs,order⟩ :=
    kernel_traffic (W := W) (b := b) src le_rfl le_rfl args data
      (Nat.le_add_right ..) (Nat.le_add_left ..) hy val
  let k := log.length
  have path := trace.steps
  have fr := trace.frame
  have pre := trace.writes
  have keep := kept fr
  refine ⟨⟨u,k,path,cost,out,fr,pre⟩,u,k,path,cost,pre,fr,keep,out,?_⟩
  intro P v hm live here
  obtain ⟨z,hz,paid⟩ := place regular path pre hm live here
  have h : Placed A p d x y q P v z k :=
    ⟨paid,cost,hz.symm ▸ out,hz.symm ▸ keep.args args,hz.symm ▸ keep.words src.le data,
     log,rfl,obs P v hm live here,order⟩
  exact ⟨z,hz,h,paid.law,h.pc,paid.live,h.result.cap,paid.bill,h.time,h.prefix_safe,
    fun _ hj _ ha => h.preserved hj ha,paid.resume⟩

theorem placed_run (src : 257 < p) (args : Args m n p d x y v.mem)
    (data : WordsAt v.mem p (Spec.basisFields A)) (hy : 0 < y) (val : (x : ℚ) / y = q)
    (live : v.halted = false) (here : At P v.pc (code v.pc)) :
    ∃ z k, Placed A p d x y q P v z k := by
  obtain ⟨_,_,_,_,_,_,_,_,_,go⟩ := release src args data hy val
  obtain ⟨z,_,h,_⟩ := go P v rfl live here
  exact ⟨z,_,h⟩

#print axioms charge
#print axioms timeBudget
#print axioms polynomial
#print axioms release
#print axioms placed_run

end CVPRelease.CorrFuel
