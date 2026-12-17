import ExactCVP.ReleaseGroupAccount

/-! # The physical timeout exits, including rejection after a prior hit -/
namespace CVPRelease.GroupAbort
open LinftySVP.Algorithm (Program State addressBits)
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVPRelease.GroupGate (Data Outcome Layout)
open ScheduleRAM (Checked budget window wide)
open SmallDispatch (branch branchFee)
open FlagImage (Local)
open scoped RSA.Machine.Primitives

/-- A failed join can still have materialized K pairs. At most Q were
emitted. Reserve the full possible ID interval without scanning it. -/
def stop (D : Data m n) := D.base + D.Q + D.Q

def reset : Ops :=
  [.const r[20] 0,.add r[173] r[253] r[102],.add r[173] r[173] r[102],
   .const r[183] 0,.const r[184] 0,.const r[185] 0]

def kill : List Transfers.Link :=
  [(r[173],r[234]),(r[183],r[20]),(r[184],r[20]),(r[185],r[20])]

def first (endPC pc : ℕ) := ScheduleRAM.code (block reset) pc ++ [.jmpPos 173 endPC]
def later (endPC pc : ℕ) := Transfers.program kill pc ++ [.jmpPos 173 endPC]
def writes : Finset ℕ := {20,173,183,184,185}

theorem first_length (endPC pc : ℕ) : (first endPC pc).length = 7 := rfl
theorem later_length (endPC pc : ℕ) : (later endPC pc).length = 6 := rfl

def earlyPrice (D : Data m n) (endPC : ℕ) :=
  (budget 6 (D.scale+2)).time + branchFee endPC (D.scale+2)

def latePrice (width endPC : ℕ) :=
  Transfers.price kill width + branchFee endPC width

structure Cleared (endPC f : ℕ) (v z : State) : Prop where
  pc : z.pc = endPC
  free : z.mem 173 = (f:ℤ)
  miss : z.mem 183 = 0
  row : z.mem 184 = 0
  key : z.mem 185 = 0
  frame : ∀ j, 199 < j → z.mem j = v.mem j

variable {m n f w endPC k : ℕ} {D : Data m n} {a : D.Draw} {P : Program} {s v y z : State}

theorem size (l : Layout D) (a : D.Draw) : (stop D).size ≤ D.scale+2 := by
  have cap : D.capacity < 2^D.scale :=
    Nat.size_le.mp (Nat.le_of_add_right_le (GroupGate.Layout.capacity_size (D:=D)))
  obtain ⟨q,b⟩ := (l.majorant a).2.2.2.2
  rw [Nat.size_le,stop,pow_add]
  omega

theorem covers (bad : ¬ D.Pass a) : D.next a ≤ stop D := by
  have h : D.e a ≤ D.Q := (BucketJoint.emitted_bound a).trans (min_le_right ..)
  rw [Data.next,ite_eq_right bad]
  change D.base + 2*D.e a ≤ D.base + D.Q + D.Q
  omega

theorem early (l : Layout D) (o : Outcome D P s a v k)
    (mem : y.mem = v.mem) (live : y.halted = false) (site : Guest.Placed P y.pc (first endPC y.pc)) :
    ∃ z, Local P y z (earlyPrice D endPC) ∧ Cleared endPC (stop D) v z := by
  have cap := size l a
  have base : y.mem 253 = (D.base:ℤ) := mem.symm ▸ o.output.base
  have quota : y.mem 102 = (D.Q:ℤ) := mem.symm ▸ o.frame.worker.quota
  have b := wide ((Nat.size_le_size (show D.base ≤ stop D by unfold stop;omega)).trans cap)
  have q := wide ((Nat.size_le_size (show D.Q ≤ stop D by unfold stop;omega)).trans cap)
  have sum := wide ((Nat.size_le_size (show D.base+D.Q ≤ stop D by unfold stop;omega)).trans cap)
  have add : LinftySVP.Algorithm.bits ((D.base:ℤ)+D.Q) ≤ ((window (D.scale+2)).env 0).width := by
    rw [← Nat.cast_add]; exact sum
  have safe : safeBlock (window (D.scale+2)) reset y.mem := by
    simp [reset,safeBlock,safeOp,LinftySVP.Algorithm.Structured.Named.Op.lower,instruction,eval,
      operands,memoryAddresses,Finsupp.update_apply,base,quota,b,q,add]
    simp [window]
  have wr : writesIn writes reset y.mem := by
    simp [reset,writesIn,LinftySVP.Algorithm.Structured.Named.Op.lower,writeAddress,writes]
  have ok : Checked (D.scale+2) reset y.mem (evalBlock reset y.mem) writes := ⟨safe,wr,rfl⟩
  unfold first at site
  obtain ⟨u,r,eq⟩ := ok.placed (n:=6) rfl rfl (by decide) rfl live (Compile.placed_left site)
  have done : u.mem 173 = (stop D:ℤ) ∧ u.mem 183 = 0 ∧ u.mem 184 = 0 ∧ u.mem 185 = 0 := by
    simp [eq,reset,evalBlock,LinftySVP.Algorithm.Structured.Named.Op.lower,eval,Finsupp.update_apply,
      base,quota,stop]
  have step : Local P y u (budget 6 (D.scale+2)).time :=
    ⟨⟨6,Nat.le_mul_of_pos_left _ (by omega),r.run_eq⟩,r.paid,r.live⟩
  have next := Compile.placed_right site
  have fetch : P[u.pc]? = some (.jmpPos 173 endPC) := by rw [r.next];exact next 0 (by simp)
  obtain ⟨z,jump,same,pc⟩ := branch 173 (by decide) done.1 cap r.live fetch
  have pos : 0 < stop D := by have := l.high;have := D.past;unfold stop;omega
  rw [ite_eq_left pos] at pc
  refine ⟨z,step.join jump,pc,same.symm ▸ done.1,same.symm ▸ done.2.1,
    same.symm ▸ done.2.2.1,same.symm ▸ done.2.2.2,?_⟩
  intro j hj
  rw [same,r.frame _ (by simp [writes];omega),mem]

theorem late (free : v.mem 234 = (f:ℤ)) (high : 0 < f) (bound : f.size ≤ w)
    (live : v.halted = false) (site : Guest.Placed P v.pc (later endPC v.pc)) :
    ∃ z, Local P v z (latePrice w endPC) ∧ Cleared endPC f v z := by
  have good : Transfers.valid kill := by
    simp [Transfers.valid,kill,Transfers.src,Transfers.dest,List.nodup_cons]
  have small : Transfers.bounded kill w v.mem := by
    simp only [Transfers.bounded,kill,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
      implies_true,and_true]
    have b : LinftySVP.Algorithm.bits (v.mem 234) ≤ w := by rw [free];exact bound
    exact ⟨b,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  unfold later at site
  obtain ⟨u,r,step,out⟩ := Transfers.execute good small live (Compile.placed_left site)
  have next := Compile.placed_right site
  have fetch : P[u.pc]? = some (.jmpPos 173 endPC) := by rw [r.next];exact next 0 (by simp)
  have ptr : u.mem 173 = v.mem 234 := out (r[173],r[234]) (by decide)
  have flag : u.mem 183 = 0 := out (r[183],r[20]) (by decide)
  have row : u.mem 184 = 0 := out (r[184],r[20]) (by decide)
  have key : u.mem 185 = 0 := out (r[185],r[20]) (by decide)
  obtain ⟨z,jump,same,pc⟩ := branch 173 (by decide) (ptr.trans free) bound r.live fetch
  rw [ite_eq_left high] at pc
  refine ⟨z,step.join jump,pc,same.symm ▸ ptr.trans free,same.symm ▸ flag,same.symm ▸ row,
    same.symm ▸ key,?_⟩
  intro j hj
  rw [same,r.frame _ (by simp [Transfers.touched,Transfers.writes,Transfers.dest,kill];omega)]

#print axioms first
#print axioms later
#print axioms early
#print axioms late
end CVPRelease.GroupAbort
