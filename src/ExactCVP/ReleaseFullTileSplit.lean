import ExactCVP.ReleaseFullTilePlaced

/-! # The breakpoint between the copies and the three matrix writers -/
namespace CVPRelease.FullTile

open CVP.BlockSearch
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt FitsTable RowAt)
open Split (IntTable)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
variable {H : Program} {s t : State} {a b c d T w : ℕ} {l : Locations}
  {J : Split.IntInput a b c d} {g : Split.BlockId a b c T}


/-- All three spans use the same end PC for billing. -/
structure Breakpoints (H : Program) (s v y t : State) (l : Locations) (w : ℕ)
    (J : Split.IntInput a b c d) (g : Split.BlockId a b c T) : Prop where
  trace : Stages l w J g s.mem v.mem y.mem t.mem
  init : Span (window a b c l.pad T d w) (s.pc+232) H s v 13
  first : v.pc = s.pc+13
  running : v.halted = false
  copy : Span (window a b c l.pad T d w) (s.pc+232) H v y (padsTicks T d)
  middle : y.pc = s.pc+115
  live : y.halted = false
  score : Span (window a b c l.pad T d w) (s.pc+232) H y t (tilesTicks T d)
  copyFrame : WritePrefix H s (13+padsTicks T d) (setupWrites ∪ changes l.pad (triple (T*d)))
  scoreFrame : WritePrefix H y (tilesTicks T d) (changes (src l.pad T d) (triple (T*T)))

theorem Return.split (r : Return H s t l w J g) : ∃ v y, Breakpoints H s v y t l w J g := by
  obtain ⟨m,u,e⟩ := r.trace
  have here : At H s.pc (fragment ctl (lowered (.seq setup (.seq pads tiles))) s.pc) := r.site
  obtain ⟨v,hv,pc1,lv,sp1⟩ := e.init.steps s rfl
  subst m
  have init := sp1 H r.start here.first (s.pc+232) (by change s.pc+13 ≤ _; omega)
  have tail : At H v.pc (fragment ctl (lowered (.seq pads tiles)) v.pc) := by
    rw [pc1]
    exact here.second
  have lv' := lv r.start
  obtain ⟨y,hy,pc2,ly,sp2⟩ := e.copy.steps v rfl
  subst u
  have first : v.pc = s.pc+13 := pc1
  have copy := sp2 H lv' tail.first (s.pc+232) (by change v.pc+102 ≤ _; omega)
  have last : At H y.pc (fragment ctl (lowered tiles) y.pc) := by
    rw [pc2]
    exact tail.second
  have mid : y.pc = s.pc+115 := by
    change y.pc = v.pc+102 at pc2
    omega
  have ly' := ly lv'
  obtain ⟨z,_,_,_,sp3⟩ := e.score.steps y rfl
  have score := sp3 H ly' last (s.pc+232) (by change y.pc+117 ≤ _; omega)
  have eq : z = t := by
    have same := (init.join (copy.join score)).run
    change run H (ticks T d) s = PMF.pure z at same
    rw [r.run_eq] at same
    exact (PMF.mem_support_pure_iff ..).mp (by rw [same]; simp)
  subst z
  exact ⟨v,y,e,init,first,lv',copy,mid,ly',score,
    writePrefix_append init.run
      (writePrefix_mono (e.init.writes H s rfl r.start here.first) Finset.subset_union_left)
      (writePrefix_mono (e.copy.writes H v rfl lv' tail.first) Finset.subset_union_right),
    e.score.writes H y rfl ly' last⟩

variable {v y : State}

/-- Even an arbitrary old signed array survives up to the first scoring
instruction. In particular no part of it was used to lay out the pads. -/
theorem Breakpoints.untouched (b0 : Breakpoints H s v y t l w J g) {j : ℕ}
    (hj : j ≤ 13+padsTicks T d) {z : State} (hz : z ∈ (run H j s).support) :
    ∀ i ≥ src l.pad T d, z.mem i = s.mem i := by
  intro i hi
  have := b0.trace.entry.layout.high
  unfold src at hi
  exact b0.copyFrame.frame j hj z hz i (by
    rw [Finset.mem_union,mem_setupWrites,mem_changes]
    omega)

/-- During scoring, the copy outputs and computed ports are read-only. -/
theorem Breakpoints.stable (b0 : Breakpoints H s v y t l w J g) {j : ℕ}
    (hj : j ≤ tilesTicks T d) {z : State} (hz : z ∈ (run H j y).support) :
    Prepared l J g z.mem ∧ Padded l.pad J g z.mem := by
  have lay := b0.trace.entry.layout
  have fr := b0.scoreFrame.frame j hj z hz
  exact ⟨b0.trace.ready.keep lay (Nat.le_add_right ..) fr,
    b0.trace.data.keep lay.high le_rfl fr⟩

theorem Return.padded_at (r : Return H s t l w J g) :
    ∃ y : State, run H (13+padsTicks T d) s = PMF.pure y ∧
      y.pc = s.pc+115 ∧ y.halted = false ∧ Prepared l J g y.mem ∧ Padded l.pad J g y.mem ∧
      (∀ i ≥ src l.pad T d, y.mem i = s.mem i) ∧ run H (tilesTicks T d) y = PMF.pure t := by
  obtain ⟨v,y,e⟩ := r.split
  have reach := (e.init.join e.copy).run
  exact ⟨y,reach,e.middle,e.live,e.trace.ready,e.trace.data,
    e.untouched le_rfl (by rw [reach,PMF.mem_support_pure_iff]),e.score.run⟩

#print axioms Return.split
#print axioms Return.padded_at
#print axioms Breakpoints.stable

end CVPRelease.FullTile
