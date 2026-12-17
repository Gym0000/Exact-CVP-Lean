import ExactCVP.ReleaseGreedyGate
import ExactCVP.ReleaseTinyScan

/-!
# Real dispatch and zero fallback for the finite exceptional branch

The fallback uses n words at the established clean frontier and sets
the destination just beyond them. The final conditional jump is taken
because this destination is a positive physical address.
-/
namespace CVPRelease.SmallDispatch
open LinftySVP.Algorithm (State Program WellFormed addressBits)
open LinftySVP.Algorithm.Structured (testState testState_pc)
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVPRelease.ScheduleRAM
open FlagImage (Local)

variable {n L q d F pc target val : ℕ} {U : Tiny.Change n} {s : State} {H : Program}

def ops (r : Fin 256) : Ops :=
  [.const ⟨20,by decide⟩ 0,
   .add ⟨202,by decide⟩ r ⟨20,by decide⟩,
   .add ⟨204,by decide⟩ ⟨202,by decide⟩ ⟨240,by decide⟩]

def fall (r : Fin 256) (pc target : ℕ) : Program :=
  code (block (ops r)) pc ++ [.jmpPos 204 target]

theorem length (r : Fin 256) (pc target : ℕ) : (fall r pc target).length = 4 := rfl

def branchFee (target bound : ℕ) := 9 + addressBits target + bound

theorem branch (r : ℕ) (low : r < 256) (load : s.mem r = (val:ℤ))
    (h : val.size ≤ F) (live : s.halted = false) (here : H[s.pc]? = some (.jmpPos r target)) :
    ∃ t, Local H s t (branchFee target F) ∧ t.mem = s.mem ∧
      t.pc = if 0 < val then target else s.pc+1 := by
  have width : addressBits r ≤ 8 := Nat.size_le.mpr low
  have path := Clear.Path.jump (E:=∅) live here load
  refine ⟨testState r target s,⟨⟨1,by unfold branchFee; omega,path.run_eq⟩,
    ?_,path.live⟩,rfl,?_⟩
  · rw [path.time]
    change addressBits val ≤ F at h
    unfold branchFee; omega
  · simp only [testState_pc,load,Int.natCast_pos]

def writes : Finset ℕ := {20,202,204}

theorem copies {r : Fin 256} (hr : r.val = 216 ∨ r.val = 246)
    (src : s.mem r.val = (d:ℤ)) (rank : s.mem 240 = (n:ℤ))
    (live : s.halted = false) (site : Guest.Placed H s.pc (code (block (ops r)) s.pc)) :
    ∃ t, Return H (ops r) (d.size+n.size) 3 writes s t ∧
      t.mem 202 = (d:ℤ) ∧ t.mem 204 = ((d+n:ℕ):ℤ) := by
  let B := d.size+n.size
  have w₁ : addressBits d ≤ ((window B).env 0).width := wide (Nat.le_add_right ..)
  have w₂ : addressBits n ≤ ((window B).env 0).width := wide (Nat.le_add_left ..)
  have ne : r.val ≠ 20 := by omega
  have safe : safeBlock (window B) (ops r) s.mem := by
    simp [ne,ops,safeBlock,safeOp,LinftySVP.Algorithm.Structured.Named.Op.lower,instruction,eval,operands,
      memoryAddresses,Finsupp.update_apply,src,rank,w₁,w₂]
    simp [window]
    omega
  have stores : writesIn writes (ops r) s.mem := by
    simp [ops,writes,writesIn,LinftySVP.Algorithm.Structured.Named.Op.lower,writeAddress]
  have path : Checked B (ops r) s.mem (evalBlock (ops r) s.mem) writes := ⟨safe,stores,rfl⟩
  obtain ⟨t,mv,out⟩ := path.placed (n:=3) rfl rfl (by decide) rfl live site
  exact ⟨t,mv,by simp [ne,out,ops,evalBlock,LinftySVP.Algorithm.Structured.Named.Op.lower,eval,Finsupp.update_apply,src],
    by simp [ne,out,ops,evalBlock,LinftySVP.Algorithm.Structured.Named.Op.lower,eval,Finsupp.update_apply,src,rank]⟩

def skipFee (target F : ℕ) := (budget 3 (F+F)).time + branchFee target F

theorem fallback {r : Fin 256} (hr : r.val = 216 ∨ r.val = 246)
    (src : s.mem r.val = (d:ℤ)) (rank : s.mem 240 = (n:ℤ))
    (len : s.mem 242 = (L:ℤ)) (ptr : s.mem 245 = (q:ℤ)) (matrix : Edge.TableAt s.mem q U)
    (high : 258 ≤ q) (below : q+n*n ≤ d) (clean : Guest.Clean d s.mem)
    (cap : (d+n).size ≤ F) (wf : WellFormed s) (live : s.halted = false)
    (site : Guest.Placed H s.pc (fall r s.pc target)) :
    ∃ t, Local H s t (skipFee target F) ∧ t.pc = target ∧
      SearchFork.Output L F U (fun _ => 0) t := by
  unfold fall at site
  obtain ⟨u,mv,x,y⟩ := copies hr src rank live (Compile.placed_left site)
  have path := Compile.placed_right site
  have fetch : H[u.pc]? = some (.jmpPos 204 target) := by
    rw [mv.next]
    exact path 0 (by simp)
  obtain ⟨v,next,eq,pc⟩ := branch 204 (by decide) y cap mv.live fetch
  rw [ite_eq_left (by omega)] at pc
  have le := budget_mono (n:=3) (Nat.add_le_add
    ((Nat.size_le_size (Nat.le_add_right d n)).trans cap)
    ((Nat.size_le_size (Nat.le_add_left n d)).trans cap))
  have act : Local H s u (budget 3 (F+F)).time :=
    ⟨⟨3,Nat.le_mul_of_pos_left _ (by omega),mv.run_eq⟩,
      mv.paid.trans (Nat.add_le_add_left le.2 _),mv.live⟩
  have keep (j : ℕ) (lo : 240 ≤ j) : v.mem j = s.mem j := by
    rw [eq]; exact mv.frame j (by simp [writes];omega)
  have run := act.join next
  exact ⟨v,run,pc,run.live,run.well wf,q,d,d+n,high,by omega,by omega,le_rfl,cap,
    (keep 240 le_rfl).trans rank,(keep 242 (by decide)).trans len,(keep 245 (by decide)).trans ptr,
    eq.symm ▸ x,eq.symm ▸ y,fun i j => (keep _ (by omega)).trans (matrix i j),
    fun j => (keep _ (by omega)).trans (clean _ (by omega))⟩

#print axioms fall
#print axioms fallback
end CVPRelease.SmallDispatch
