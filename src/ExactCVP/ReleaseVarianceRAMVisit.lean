import ExactCVP.ReleaseVarianceRAMStores

/-! # A strictly ordered sequence of physical pair writes -/

namespace CVPRelease.VarianceRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits tapeBound)
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Algorithm (init step_deterministic deterministicState run_add run_halted)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open GaussRAM (relocate Aligned PriceTrace)
open CenterRAM (image image_at relocated uses)


variable {k H p left start target n fuel : ℕ} {i : Fin k} {W : Window}
  {x : Data k} {a : Bases} {m u : Memory} {P : Program} {s v : State}

/-- At a guard following a completed prefix of length done, the remaining
saves occur at the same two instructions and in increasing index order. -/
def Schedule (P : Program) (target : ℕ) (s : State) (x : Data k) (a : Bases)
    (done fuel : ℕ) : Prop :=
  ∃ clock : Fin k → ℕ,
    (∀ i, done ≤ i.val → Visit P target s x a i (clock i) ∧ clock i + 9 ≤ fuel) ∧
    ∀ i j : Fin k, done ≤ i.val → i < j → clock i + 9 < clock j

theorem Schedule.prepend {done : ℕ} (path : run P n s = PMF.pure v)
    (h : Schedule P target v x a done fuel) : Schedule P target s x a done (n+fuel) := by
  obtain ⟨clock, visits, order⟩ := h
  refine ⟨fun i => n+clock i, fun i hi => ⟨(visits i hi).1.prepend path, ?_⟩, ?_⟩
  · have := (visits i hi).2
    dsimp only
    omega
  · intro i j hi lt
    have := order i j hi lt
    dsimp only
    omega

theorem Schedule.cons (here : Visit P target s x a i start) (early : start+9 < n)
    (path : run P n s = PMF.pure v) (h : Schedule P target v x a (i.val+1) fuel) :
    Schedule P target s x a i.val (n+fuel) := by
  obtain ⟨clock, later, order⟩ := h
  refine ⟨fun j => if j = i then start else n+clock j, ?_, ?_⟩
  · intro r hr
    by_cases e : r = i
    · subst r
      simp only [ite_true]
      exact ⟨here, by omega⟩
    · have lt : i.val+1 ≤ r.val := by have := Fin.val_ne_of_ne e; omega
      simp only [ite_eq_right e]
      have := (later r lt).2
      exact ⟨(later r lt).1.prepend path, by omega⟩
  · intro r t hr lt
    have nt : t ≠ i := by omega
    simp only [ite_eq_right nt]
    by_cases e : r = i
    · simp only [ite_eq_left e]
      omega
    · have hl : i.val+1 ≤ r.val := by have := Fin.val_ne_of_ne e; omega
      simp only [ite_eq_right e]
      have := order r t hl lt
      omega

/-- Factor a returning iteration at the two boundaries of the save.
Uniqueness of the live return relates this clock to the counted path. -/
theorem body_visit (l : Layout W a k H p) (h : Input x a p m) (fit : x.fieldBits ≤ H)
    (i : Fin k) (hj : i.val+(left+1) = k) (prog : Progress x H i.val (left+1) m)
    (path : Steps W body m u fuel) (hm : s.mem = m) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered body) s.pc)) :
    ∃ t, Visit P (s.pc+42) s x a i t ∧ t+9 ≤ fuel := by
  obtain ⟨v, t, first, _, ⟨num, den, small⟩, f, _⟩ := reduce_run l h fit i prog.index
  obtain ⟨z, savePath, saved, g, visit⟩ := save_visit l i ((f 211 (by simp)).trans prog.index)
    ((f 252 (by simp)).trans h.dst) num den small
  have keep (r : ℕ) (lo : 200 ≤ r) (hi : r ≤ 255) : z r = m r := by
    apply (frame_union_trans f g)
    have := l.qsHigh
    simp only [saveWrites, Finset.mem_union, mem_temps, mem_rg]
    omega
  have next : Progress x H i.val (left+1) z :=
    ⟨(keep 211 (by decide) (by decide)).trans prog.index,
     (keep 210 (by decide) (by decide)).trans prog.counter,
     (keep 212 (by decide) (by decide)).trans prog.peak, prog.small⟩
  obtain ⟨_, j, rest, _⟩ := tail_run l i hj next saved small
  have eq := Attempt.steps_unique path (first.seq (savePath.seq rest))
  obtain ⟨y, mem, pc, awake, exec⟩ := first s hm
  have atSave : At P y.pc (fragment ctl (lowered save) y.pc) := pc ▸ code.second.first
  have event := (visit y mem (awake live) P atSave).prepend (exec P live code.first _ le_rfl).run
  rw [pc, Nat.add_zero] at event
  exact ⟨t, event, by omega⟩

#print axioms Schedule.cons
#print axioms body_visit

end CVPRelease.VarianceRAM
