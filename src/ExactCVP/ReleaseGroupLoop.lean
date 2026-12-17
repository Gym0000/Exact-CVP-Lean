import ExactCVP.ReleaseGroupOne

/-! # A single physical traversal with only one group visit left to plug in -/
namespace CVPRelease.GroupCycle
open LinftySVP.Algorithm (Program State WellFormed)
open GroupGate (Data Input)
open GroupEngine (Budget reserve price)
open GroupState (Room Result AtPC)
open FlagImage (Stage Local)
open Spec (Basis Coeff)
open TileRows (hashPairs)

def endAt (v : Visit) (pc : ℕ) (exitPC : ℕ) := back v exitPC (pc+806) + 1

def program (v : Visit) (exitPC pc : ℕ) : Program :=
  GroupEntry.program exitPC pc ++ code v exitPC (pc+806)

theorem program_length (v : Visit) (exitPC pc : ℕ) :
    pc + (program v exitPC pc).length = endAt v pc exitPC := by
  simp only [program,endAt,back,List.length_append,GroupEntry.length,length];omega

variable {m n step work endPC : ℕ} {D : Data m n} {a : D.Draw} {P Z : Program}
    {s z : State} {A : Basis m n} {t t₁ t₂ : Fin m → ℚ} {T : ℕ → ℕ}
    {v : Visit} {b : Budget}

theorem run (h : Input D s.mem) (fresh : Guest.Clean D.p s.mem)
    (r : Room D b step) (enough : Enough D (s.pc+806) endPC work b)
    (p : Sites P v endPC (s.pc+806))
    (one : D.Pass a → One D a P Z T s A t t₁ t₂ v (s.pc+806) endPC work step b)
    (wf : WellFormed z) (route : GroupEntry.Routed D P s endPC a z) :
    ∃ μ, Stage P z (reserve D b)
      (DenseCoeff.onDrawWith D.c A t t₁ t₂ D.shift D.xs D.ys (DenseCoeff.interpret n Z T) a)
      (Result D s endPC b) μ := by
  rcases route with e|e
  · have init := GroupState.init e h.layout fresh wf A t b step
    obtain ⟨μ,stage⟩ := OnlineLimit.groups P Z D.c T A t t₁ t₂ D.shift D.xs D.ys a z
      b.group b.tile b.finish (AtPC D a P s A t b step (s.pc+806)) (Result D s endPC b)
      e.ok (cases p r enough (one e.ok)) init
    exact ⟨μ,SearchFork.weaken stage (Nat.add_le_add_right (Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (D.fits a e.ok)))
      (Nat.mul_le_mul_right _ (Nat.sub_le ..))) _)⟩
  · rw [← OnlineLimit.onDraw,OnlineLimit.online,ite_eq_right e.bad]
    have still : Local P z z (reserve D b) :=
      ⟨⟨0,Nat.zero_le _,rfl⟩,Nat.le_add_right ..,e.live⟩
    exact Stage.point still _ (GroupState.first_miss e r h fresh)

/-- The visit body is shared by every distinct key and every accepted
draw. Its remaining assumptions concern only a single visit in the actual
host. Both numeric branches of the loop and the first timeout are paid. -/
theorem execute (h : Input D s.mem) (fresh : Guest.Clean D.p s.mem)
    (live : s.halted = false) (wf : WellFormed s)
    (site : Guest.Placed P s.pc (program v endPC s.pc))
    (r : Room D b step) (enough : Enough D (s.pc+806) endPC work b)
    (one : Guest.Placed P (s.pc+806+2) (v endPC (s.pc+806+2)) →
      ∀ a, D.Pass a → One D a P Z T s A t t₁ t₂ v (s.pc+806) endPC work step b) :
    ∃ μ, Stage P s (price D P s endPC b)
      (DenseCoeff.law D.c A t t₁ t₂ D.shift D.xs D.ys Z T)
      (Result D s endPC b) μ ∧ μ.map (fun y => GroupEngine.read n y.state.mem) =
        DenseCoeff.law D.c A t t₁ t₂ D.shift D.xs D.ys Z T := by
  unfold program at site
  obtain ⟨ν,start⟩ := GroupEntry.execute h live (Compile.placed_left site)
  have loop := Compile.placed_right site
  rw [GroupEntry.length] at loop
  have p := sites loop
  have eq : DenseCoeff.law D.c A t t₁ t₂ D.shift D.xs D.ys Z T =
      (Truncate.uniform D.Draw).bind
        (DenseCoeff.onDrawWith D.c A t t₁ t₂ D.shift D.xs D.ys (DenseCoeff.interpret n Z T)) := by
    unfold DenseCoeff.law DenseCoeff.runWith
    rw [Nat.log2_eq_log_two,← Truncate.readDraw_uniform,PMF.bind_map]
    rfl
  rw [eq]
  obtain ⟨μ,done⟩ := start.follow
    (DenseCoeff.onDrawWith D.c A t t₁ t₂ D.shift D.xs D.ys (DenseCoeff.interpret n Z T))
    (after:=Result D s endPC b) (c:=reserve D b)
    (fun y hy entry => run h fresh r enough p (one p.inside y.value)
      (Verdict.run_wellFormed P _ wf (start.segment.physical y hy)) entry)
  refine ⟨μ,done,?_⟩
  rw [← done.law,PMF.map,PMF.map]
  exact Flow.bind_on fun y hy => congrArg PMF.pure (done.post y hy).1.1.read_row

#print axioms program
#print axioms run
#print axioms execute
end CVPRelease.GroupCycle
