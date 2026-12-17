import ExactCVP.ReleaseDynReady
import ExactCVP.ReleaseShotStore

/-! # A fixed-size loop around the actual SVP decoder and row writer -/
namespace CVPRelease.Dyn
open LinftySVP.Algorithm (Program State Memory EveryExecution addressBits)
open LinftySVP.Algorithm.Structured (testState testState_pc)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open SVPBoost (Ready Reply)
open CVPRelease.Flow
open ShotStore (shotCode shotTicks shotPrice)
open Spec (Basis Coeff svpBits)

variable {H S : Program} {pc p F out d n k K base T : ℕ}
    {s t : State} {x : List Bool}

def body (pc : ℕ) (S : Program) : Program := shotCode S pc ++ [.jmpPos 125 pc]
def stop (pc : ℕ) (S : Program) := pc + (135+16*S.length)
def program (pc : ℕ) (S : Program) : Program := SVPBoost.saveCode pc ++ body (pc+2) S

theorem length (pc : ℕ) (S : Program) : (program pc S).length = 137+16*S.length := by
  simp only [program,body,SVPBoost.save_code,List.length_append,List.length_cons,
    List.length_nil,ShotStore.shot_length]
  omega

def jumpPrice (pc K : ℕ) := 8 + addressBits pc + addressBits K

def cap (F p pc size K n L T : ℕ) : Adaptive.Charge :=
  ⟨shotTicks n L T+1,shotPrice F p pc size K n L T+jumpPrice pc K⟩

theorem enlarge (F p pc size n L T : ℕ) (le : k ≤ K) :
    shotPrice F p pc size k n L T ≤ shotPrice F p pc size K n L T := by
  simp only [shotPrice,ShotStore.tailPrice,ShotStore.price,ShotStore.wordBound,ShortBits.width_eq]
  have := Nat.size_le_size le
  gcongr

noncomputable def driver (H S : Program) (pc F p out d n K : ℕ) (x : List Bool) (T : ℕ) :
    Traverse.Body Unit (Reply n) where
  host := H
  law _ := Decode.kernel S x T n
  cost := cap F p pc S.length K n x.length T
  ready todo s := Cursor pc (stop pc S) F p out d n K x todo.length s
  returned _ s y := Wrote s y

abbrev Answer (n : ℕ) := Exit (Reply n)

variable {μ : PMF (Answer n)} {v : Answer n}

theorem branch (pl : Guest.Placed H pc (body pc S))
    (shot : ShotStore.Shot H S F p out d base (k+1) n T s x μ)
    (start : s.pc = pc) (le : k+1 ≤ K) (high : 258 ≤ base)
    (fits : base+(k+1)*n ≤ p) (ptr : s.mem 126 = (base:ℤ)) (hv : v ∈ μ.support) :
    ∃ t fee, Adaptive.Move H ∅ ⟨1,jumpPrice pc K⟩ v.state t fee ∧
      Cursor pc (stop pc S) F p out d n K x k t ∧ Wrote s ⟨v.value,t,v.ticks+fee.ticks⟩ := by
  obtain ⟨ready,atPC,_,counter,pos,stored,old⟩ := shot.result hv
  rw [start] at atPC
  rw [Nat.add_sub_cancel] at counter
  have here := Compile.placed_right (show Guest.Placed H pc
    (shotCode S pc ++ [.jmpPos 125 pc]) from pl)
  have fetch : H[v.state.pc]? = some (.jmpPos 125 pc) := by
    rw [atPC]
    exact here 0 (by simp)
  let t := testState 125 pc v.state
  let cost : Adaptive.Charge := ⟨1,8 + addressBits pc + addressBits k⟩
  have action : Adaptive.Move H ∅ ⟨1,jumpPrice pc K⟩ v.state t cost :=
    ⟨Clear.Path.jump ready.live fetch counter, le_rfl,
      Nat.add_le_add_left (Nat.size_le_size (by omega : k ≤ K)) _⟩
  have same : t.mem = v.state.mem := rfl
  have next : t.pc = head pc (stop pc S) k := by
    rw [show t = testState 125 pc v.state from rfl, testState_pc, counter,atPC,
      ShotStore.shot_length,head,stop]
    split <;> split <;> omega
  have input := unchanged ready (action.well ready.well) action.path.live same
  refine ⟨t,cost,action,⟨input,next,same.symm ▸ counter,by omega,base+n,?_,by omega,?_⟩,?_⟩
  · rw [same,pos]
  · rw [Nat.succ_mul] at fits
    omega
  · refine ⟨?_,?_,?_⟩
    · change v.state.mem 126 = s.mem 126+n
      rw [ptr,pos,Nat.cast_add]
    · rw [ptr,Int.toNat_natCast]
      exact stored
    · rw [ptr,Int.toNat_natCast]
      exact old

theorem step (pl : Guest.Placed H pc (body pc S))
    (sol : EveryExecution S x (T+1) T T (fun _ => True)) (F p out d n K : ℕ) :
    Traverse.Step (driver H S pc F p out d n K x T) := by
  constructor
  intro _ todo s ready
  change Cursor pc (stop pc S) F p out d n K x (todo.length+1) s at ready
  have start : s.pc = pc := ready.here.trans (ite_eq_right (Nat.succ_ne_zero _))
  obtain ⟨base,ptr,high,room⟩ := ready.space
  have enough : base+n ≤ p := by rw [Nat.succ_mul] at room; omega
  have site : Guest.Placed H s.pc (shotCode S s.pc) := by
    rw [start]
    exact Compile.placed_left (show Guest.Placed H pc (shotCode S pc ++ [.jmpPos 125 pc]) from pl)
  obtain ⟨μ,one⟩ := ShotStore.shot ready.start high enough ready.count ptr
    (Nat.succ_pos _) site sol
  let post (v : Answer n) (t : State) (fee : Adaptive.Charge) :=
    Cursor pc (stop pc S) F p out d n K x todo.length t ∧
      Wrote s ⟨v.value,t,v.ticks+fee.ticks⟩
  obtain ⟨ν,run,law,valid⟩ := Flow.postprocess one.physical id post
    (cap:=⟨1,jumpPrice pc K⟩) (E:=∅)
    (fun y hy => branch pl one start ready.enough high room ptr hy)
  rw [PMF.map_id,one.law] at law
  refine ⟨ν,run,law,?_⟩
  intro y hy
  obtain ⟨v,hv,cost,jump,⟨more,wrote⟩,ticks,value⟩ := valid y hy
  refine ⟨more,?_,?_⟩
  · exact (show Wrote s y from ⟨wrote.ptr,by rw [value]; exact wrote.cells,wrote.prior⟩)
  · have h := (one.cost hv).1
    rw [start] at h
    have charged := h.trans (Nat.add_le_add_left
      (enlarge F p pc S.length n x.length T ready.enough) _)
    rw [jump.path.time]
    exact (Nat.add_le_add charged jump.bound.2).trans_eq (Nat.add_assoc ..)

#print axioms program
#print axioms step
end CVPRelease.Dyn
