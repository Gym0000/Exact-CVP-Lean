import ExactCVP.ReleaseFlagStage

/-! # Actual control, batch law and cumulative charge for each pivot step -/
noncomputable section
namespace CVPRelease.FlagImage
open LinftySVP.Algorithm (Program State run WellFormed)
open CVPRelease.Flow (Exit)
open CVP.Parameters (Schedule)
open Spec (Basis cvpBits svpBits)
open Greedy (Tapes replay record query)
open FlagLayout (Bases)

variable {p : Fragments} {H S : Program} {c : Schedule} {b : Budget} {m n : ℕ}
    {A : Basis m n} {t : Fin m → ℚ} {s u : State} {x : Tapes n} {i : Fin n}
    {a : Bases} {l : Slots} {ρ : ℝ}

def empty (n : ℕ) : Tapes n := fun _ => []

theorem bootstrap (loc : Sites p H S) (tasks : Tasks p H S c b A t)
    (h : ColumnGate.Ready c A t s) :
    let L := (cvpBits A t).length
    ∃ ν, Stage H s (b.boot n L + guardFee p S n) (PMF.pure (empty n))
      (fun x => Cursor p S c b A t x 0) ν := by
  intro L
  obtain ⟨u,init,pc,data⟩ := tasks.setup s h loc.setup
  have left : u.mem 248 = (n:ℤ) := data.header.left
  obtain ⟨v,k,go,limit,time,atPC,live,same⟩ := enter loc pc init.live left data.header.one
  have tr := init.join (show Local H u v (guardFee p S n) from ⟨⟨_,limit,go⟩,time,live⟩)
  refine Stage.point tr _ ⟨live,tr.well h.well,atPC,FlagLayout.initial L m n,?_,?_⟩
  · rw [resident,GramRebase.start,replay,Tiny.start_eq,same]
    exact data
  · have front := ColumnRAM.frontier_le (Wire.cvpBits_entry_count A t)
    simp only [FlagLayout.initial,reached,start,L,Nat.zero_mul,Nat.add_zero]
    exact Nat.add_le_add_right front _

theorem Launch.batch (h : Launch p b A t x i a s u l) (loc : Sites p H S)
    (hs : Spec.ExactSVP S ρ) (full : LinearIndependent ℚ A.col)
    (le : a.free ≤ reached b.grow n (cvpBits A t).length i.val) :
    ∃ ν, Stage H u (pick p S (Rect.cost hs) b.grow n (cvpBits A t).length)
      (Greedy.batch S (Rect.cost hs) (Driver.rounds n) (query A x i))
      (fun r z => Picked p S b A t x i a s z r) ν := by
  have bounds := InputBounds.input full t
  have q := (bounds.step x i).request
  have clear := (GramRebase.request t x full i).2.2
  have placed : Guest.Placed H u.pc (BatchPick.program u.pc S) := by rw [h.pc]; exact loc.batch
  obtain ⟨ν,actual⟩ := BatchPick.execute h.ready q.legal clear placed
    (Greedy.query_trial A hs full x i).1
  have toBank : l.wire ≤ l.bank := by
    have := h.ready.call.fits
    omega
  have paid := pick_le (p:=p) (S:=S) (U:=Rect.cost hs) (h.high_le le)
    toBank (Nat.sub_le n i.val) bounds.rows q.length
  rw [← h.pc] at paid
  refine ⟨ν,actual.physical.weaken ((BatchPick.ticks_le ..).trans paid),actual.law,?_⟩
  intro z hz
  obtain ⟨_,_,_,_,_,_,_,_,time,_⟩ := actual.valid z hz
  exact ⟨h.next actual hz,time.trans (Nat.add_le_add_left paid _)⟩

theorem Picked.commit {z : State} {r : SVPBoost.Tape (n-i.val)}
    (h : Picked p S b A t x i a s z r) (loc : Sites p H S) (tasks : Tasks p H S c b A t)
    (data : resident c A t x i.val a s)
    (le : a.free ≤ reached b.grow n (cvpBits A t).length i.val) :
    ∃ u, Local H z u (b.post n (cvpBits A t).length + guardFee p S n) ∧
      Cursor p S c b A t (record x i r) (i.val+1) u := by
  obtain ⟨v,q,mv,pc,new,bound⟩ := tasks.update x i a s z r data le h loc.update
  obtain ⟨u,go,time,atPC,live,eq⟩ := back loc pc mv.live (i.val+1) new.header.left
  have tr := mv.join (show Local H v u (guardFee p S n) from
    ⟨⟨1,by unfold guardFee; omega,go⟩,time,live⟩)
  refine ⟨u,tr,live,tr.well h.well,atPC,q,?_,?_⟩
  · rw [resident,eq]; exact new
  · rw [reached,Nat.succ_mul,← Nat.add_assoc]
    exact bound.trans (Nat.add_le_add_right le _)

theorem turn (loc : Sites p H S) (tasks : Tasks p H S c b A t)
    (hs : Spec.ExactSVP S ρ) (full : LinearIndependent ℚ A.col)
    (i : Fin n) (h : Cursor p S c b A t x i.val s) :
    ∃ ν, Stage H s (one p S (Rect.cost hs) b.grow b.pre b.post n (cvpBits A t).length)
      ((Greedy.batch S (Rect.cost hs) (Driver.rounds n) (query A x i)).map (record x i))
      (fun y => Cursor p S c b A t y (i.val+1)) ν := by
  obtain ⟨a,old,bound⟩ := h.stored
  have pc : s.pc = headPC p := h.pc.trans (ite_eq_left i.isLt)
  obtain ⟨u,l,setup,ask⟩ := tasks.project x i a s old bound h.live h.well pc loc.project
  obtain ⟨ν,call⟩ := ask.batch loc hs full bound
  obtain ⟨_,acted⟩ := call.next (record x i) (after := fun y => Cursor p S c b A t y (i.val+1))
    (fun _ _ actual => actual.commit loc tasks old bound)
  exact acted.before setup

def through (p : Fragments) (S : Program) (U : CVP.Parameters.Cost) (b : Budget)
    (n L i : ℕ) :=
  b.boot n L + guardFee p S n + i * one p S U b.grow b.pre b.post n L

theorem history (loc : Sites p H S) (tasks : Tasks p H S c b A t)
    (hs : Spec.ExactSVP S ρ) (full : LinearIndependent ℚ A.col)
    (h : ColumnGate.Ready c A t s) (j : ℕ) (hj : j ≤ n) :
    ∃ μ, Stage H s (through p S (Rect.cost hs) b n (cvpBits A t).length j)
      (Greedy.history A (Driver.rounds n) S (Rect.cost hs) j)
      (fun x => Cursor p S c b A t x j) μ := by
  induction j with
  | zero =>
    rw [through,Nat.zero_mul,Nat.add_zero,Greedy.history]
    exact bootstrap loc tasks h
  | succ j ih =>
    let i : Fin n := ⟨j,hj⟩
    obtain ⟨μ,work⟩ := ih (Nat.le_of_lt hj)
    rw [through,Nat.succ_mul,← Nat.add_assoc,Greedy.history_succ A i]
    exact work.follow _ (fun _ _ ready => turn loc tasks hs full i ready)

#print axioms bootstrap
#print axioms Launch.batch
#print axioms turn
#print axioms history
end CVPRelease.FlagImage
