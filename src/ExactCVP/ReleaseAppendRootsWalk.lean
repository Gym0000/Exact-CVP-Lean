import ExactCVP.ReleaseAppendRootsVisit

/-! # A single-site forest walk, including exit through the zero branch -/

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

namespace Forest

open PeelRAM (answer firstFree)

variable {n base floor k j : ℕ} {s z y back : CPU} {P : Image}
  {xs : List (Vec n)} {ts : List (Tree n)} {t : Tree n} {m : Mem}

/-- The chronological sequence of actual returns to the guard. -/
inductive History (P : Image) (base : ℕ) {n : ℕ} :
    List (Vec n) → List (Tree n) → CPU → CPU → ℕ → Prop where
  | done {xs : List (Vec n)} {s z : CPU} (ready : Ready base xs [] s.mem)
      (exit : execute P 3 s = PMF.pure z) (mem : z.mem = s.mem.update ctl 1) :
      History P base xs [] s z 3
  | more {xs : List (Vec n)} {ts : List (Tree n)} {t : Tree n} {s y back z : CPU} {j k : ℕ} (r : Round P base t xs ts s y back j)
      (tail : History P base (xs++t.roots) ts back z k) :
      History P base xs (t::ts) s z (1+j+2+k)

structure Execution (P : Image) (base : ℕ) {n : ℕ} (xs : List (Vec n)) (ts : List (Tree n))
    (s z : CPU) (k : ℕ) : Prop where
  history : History P base xs ts s z k
  path : ExactRun (envelope ts xs.length) loop s.mem z.mem k (touched base ts xs.length)
  run : execute P k s = PMF.pure z
  bound : k ≤ budget ts
  result : Controller base 0 (xs++roots ts) z.mem

theorem done (ready : Ready base xs [] s.mem) (live : s.halted = false)
    (installed : At P s.pc (image s.pc)) : ∃ z, Execution P base xs [] s z 3 := by
  have off : ¬0 < s.mem 119 := by rw [ready.controller.remaining]; simp
  have wide : mag (s.mem 119) ≤ ((envelope [] xs.length (n := n)).env 0).width := by
    rw [ready.controller.remaining]
    exact Nat.zero_le _
  have ctrlMem := control_mem (n := n) base xs.length []
  have room : 256 < (envelope (n := n) [] xs.length).hi := by rw [envelope]; decide
  have path : ExactRun (envelope (n := n) [] xs.length) loop s.mem (s.mem.update ctl 1) 3
      (touched (n := n) base [] xs.length) :=
    ⟨Steps.whileDone off room wide,(SameOutside.refl _ _).update ctrlMem 1,
      prefixIn_whileDone off ctrlMem⟩
  obtain ⟨z,mem,_,_,spans⟩ := path.steps s rfl
  have go := (spans P live installed _ le_rfl).run
  refine ⟨z,.done ready go mem,by rw [mem]; exact path,go,le_rfl,?_⟩
  rw [mem,show roots ([] : List (Tree n)) = [] from rfl,List.append_nil]
  exact ctrl ready.controller

theorem more (r : Round P base t xs ts s y back j)
    (tail : Execution P base (xs++t.roots) ts back z k) :
    Execution P base xs (t::ts) s z (1+j+2+k) := by
  let W := envelope (t::ts) xs.length
  let E := touched base (t::ts) xs.length
  have headHi : (t.window xs.length ts.length).hi ≤ W.hi := by
    unfold W; rw [envelope]; exact le_max_left ..
  have headWide : (t.window xs.length ts.length).width ≤ W.width := by
    unfold W; rw [envelope]; exact le_max_left ..
  have tailHi : (envelope ts (xs++t.roots).length).hi ≤ W.hi := by
    unfold W; rw [List.length_append,envelope]; exact le_max_right ..
  have tailWide : (envelope ts (xs++t.roots).length).width ≤ W.width := by
    unfold W; rw [List.length_append,envelope]; exact le_max_right ..
  have first := (PeelRAM.widen r.path headHi headWide).enlarge
    (show t.changes base xs.length ⊆ E by unfold E; rw [touched]; exact Finset.subset_union_left)
  have rest := (PeelRAM.widen tail.path tailHi tailWide).enlarge
    (show touched base ts (xs++t.roots).length ⊆ E by
      unfold E; rw [List.length_append,touched]; exact Finset.subset_union_right)
  rw [r.mem] at rest
  have ctrlMem : ctl ∈ E := control_mem ..
  have wide : mag (s.mem 119) ≤ (W.env 0).width :=
    r.width.trans (Nat.add_le_add_right (Nat.add_le_add headWide
      (Nat.size_le_size (max_le_max headHi le_rfl))) _)
  have on : 0 < s.mem 119 := by rw [r.test]; omega
  refine ⟨.more r tail.history,⟨Steps.whileMore on (r.room.trans_le headHi) wide first.steps rest.steps,
    (first.frame.update ctrlMem 1).trans rest.frame,
    prefixIn_whileMore on ctrlMem first.steps first.writes rest.writes⟩,
    LayerJoin.follow r.run tail.run,?_,?_⟩
  · change _ ≤ 1 + (24+t.bound) + 2 + budget ts
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left r.bound 1) 2) tail.bound
  · rw [roots_cons,← List.append_assoc]
    exact tail.result

theorem walk (h : Layout floor base xs ts) (ready : Ready base xs ts s.mem)
    (live : s.halted = false) (installed : At P s.pc (image s.pc)) :
    ∃ z k, Execution P base xs ts s z k := by
  induction ts generalizing xs s with
  | nil =>
    obtain ⟨z,r⟩ := done ready live installed
    exact ⟨z,3,r⟩
  | cons t ts ih =>
    cases t with
    | mk a B =>
      obtain ⟨y,back,j,r⟩ := round h ready live installed
      obtain ⟨z,k,tail⟩ := ih h.tail r.next r.live (r.pc.symm ▸ installed)
      exact ⟨z,_,more r tail⟩

theorem Execution.returned (r : Execution P base xs ts s z k) (live : s.halted = false)
    (installed : At P s.pc (image s.pc)) :
    Groups.Returned (envelope ts xs.length) (s.pc+993) P s loop (budget ts)
      (touched base ts xs.length) (Controller base 0 (xs++roots ts)) z k :=
  PeelRAM.certify r.path r.run live installed le_rfl r.bound r.result

theorem Execution.runs (r : Execution P base xs ts s z k) :
    Runs (envelope ts xs.length) loop s.mem (budget ts) (touched base ts xs.length)
      (fun v => v = z.mem ∧ Controller base 0 (xs++roots ts) v) :=
  ⟨z.mem,k,r.path.steps,r.bound,⟨rfl,r.result⟩,r.path.frame,r.path.writes⟩

theorem run (h : Layout floor base xs ts) (ready : Ready base xs ts m) :
    Runs (envelope ts xs.length) loop m (budget ts) (touched base ts xs.length)
      (Controller base 0 (xs++roots ts)) := by
  let s : CPU := { pc := 0,mem := m,time := 0,peak := 0,halted := false }
  obtain ⟨z,k,r⟩ := walk (s := s) h ready rfl (At.self (image 0))
  exact ⟨z.mem,k,r.path.steps,r.bound,r.result,r.path.frame,r.path.writes⟩

#print axioms done
#print axioms more
#print axioms walk
#print axioms Execution.returned
#print axioms Execution.runs
#print axioms run

end Forest
end CVPRelease.AppendRoots
