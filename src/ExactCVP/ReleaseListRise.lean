import ExactCVP.ReleaseListEnd

/-! # A single descending and ascending program before the original-rank forest -/
namespace CVPRelease.ListSpine
open LinftySVP.Algorithm (State Memory Program)
open FlagImage (Local Stage)
open RootReturn (Data)
open GramScale (columns rhs)
open RiseLoop (base free)
open SpineLaw (Rows rank erase)
open CVPRelease.Flow (Exit)

def program (pc : ℕ) := descend pc ++
  (AuxRequest.program (pc+285) ++ DownStart.exitProgram (pc+5437))

theorem length (pc : ℕ) : (program pc).length = 5459 := by
  rw [program,List.length_append,List.length_append,descend_length,AuxRequest.program_length,
    DownStart.exit_length]

variable {m n g a H unit grow : ℕ} {D : Data m n} {s u v z : State} {P : Program}

noncomputable def price (D : Data m n) (H g a unit grow pc : ℕ) :=
  firstFee D H a pc + RiseLoop.cost (desc D H g a) AuxRequest.body unit (pc+285) +
    exitFee D H g a (ceiling D H g a grow) (pc+5437)

def Budget (D : Data m n) (H g a unit grow : ℕ) (P : Program) (s : State) : Prop :=
  ∀ v : State, v.pc = s.pc+285 → ∀ h : Descent D H g a P s v,
    AuxRequest.Budget h.original P unit grow

noncomputable def law (D : Data m n) :=
  RecPlan.build RecPlan.fair n (6+Regime.logarithm n) D.A D.t (variance D)

theorem run (move : AuxRequest.Positioned) (h : Entry D H g a s)
    (fee : Budget D H g a unit grow P s)
    (site : Guest.Placed P s.pc (program s.pc)) :
    ∃ μ, Stage P s (price D H g a unit grow s.pc) (law D)
      (fun xs z => z.pc = s.pc+5459 ∧ Ready D H g a grow s xs z) μ ∧
      μ.map (fun e => RiseLoop.readRows (rank D.A (variance D)) e.state.mem) = law D := by
  unfold program at site
  obtain ⟨v,pre,pc,r⟩ := start h (Compile.placed_left site)
  have more := Compile.placed_right site
  rw [descend_length,← pc] at more
  obtain ⟨ν,walk,_⟩ := AuxRequest.run move r.original (fee v pc r) (Compile.placed_left more)
  have tail := Compile.placed_right more
  rw [AuxRequest.program_length,pc] at tail
  obtain ⟨σ,whole⟩ := walk.before pre
  let stop := s.pc + 5437
  let aft := fun (xs : children D) (u : State) => u.pc = s.pc + 5459 ∧ Ready D H g a grow s xs u ∧
    RiseLoop.readRows (rank D.A (variance D)) u.mem = xs
  obtain ⟨μ,post⟩ := whole.next (c:=exitFee D H g a (ceiling D H g a grow) stop)
    (after:=aft) id (by
      intro e _ res
      have loc : e.state.pc = stop := by
        have pos := res.output.location
        rw [RiseLoop.program_length,AuxRequest.length,pc] at pos
        exact pos
      have placed : Guest.Placed P e.state.pc (DownStart.exitProgram e.state.pc) := by
        rw [loc];exact tail
      obtain ⟨z,pay,last,ready⟩ := finish r res placed
      rw [loc] at pay last
      refine ⟨z,pay,last,ready,?_⟩
      obtain ⟨f,ch,_,_,_,_,data⟩ := ready.data
      have count := data.count
      have addr := data.base
      have idx : base z.mem = ch := by rw [base,addr,Int.toNat_natCast]
      rw [RiseLoop.readRows,idx,count,Int.toNat_natCast]
      refine Eq.trans ?_ (List.ofFn_get e.value)
      exact congrArg List.ofFn (funext fun i => funext (data.child i)))
  have lawEq : μ.map Exit.value = law D := post.law.trans (PMF.map_id (law D))
  have clock : price D H g a unit grow s.pc =
      firstFee D H a s.pc + RiseLoop.cost (desc D H g a) AuxRequest.body unit v.pc +
        exitFee D H g a (ceiling D H g a grow) stop := by rw [pc];rfl
  rw [clock]
  refine ⟨μ,⟨post.segment,lawEq,?_⟩,?_⟩
  · intro e he
    obtain ⟨⟨loc,ready,_⟩,paid⟩ := post.post e he
    exact ⟨⟨loc,ready⟩,paid⟩
  · exact Eq.trans (CVPRelease.Repeat.map_on fun e he => (post.post e he).1.2.2) lawEq

#print axioms program
#print axioms length
#print axioms run
end CVPRelease.ListSpine
