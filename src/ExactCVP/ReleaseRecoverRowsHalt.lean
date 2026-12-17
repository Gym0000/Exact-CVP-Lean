import ExactCVP.ReleaseRecoverRowsTwice

/-! # Observation after one final physical halt

Only the host instruction immediately after the composite image is
specified here. The fuel bound is external to this program.
-/
namespace CVPRelease.RecoverRows

open Spec (Coeff)
open CVP.Checks.AVW.Vectors (TripleIndex)
open CVPRelease.Flow
open FullTile (Locations)
open LinftySVP.Algorithm (Program State Memory WellFormed run)
open RSA.RAM.Lib (rg)
open RSA.RAM.Lib.Compose (mem_rg)

variable {a b c n q d w v B N K : ℕ} {R : Twice.Tables n a b c} {h : Coeff n}
  {p : TripleIndex a b c} {D : Arrays n a b q} {L : Bases} {l : Locations}
  {C : Twice.Cleared d n} {s : State} {H Z : Program} {T : ℕ → ℕ}
  {x : Exit (TripleIndex a b c)}
open CVP.Parameters (Schedule block Fits)
variable {plan : Schedule} {ρ δ : ℝ}
variable {A : Spec.Basis d n} {t t₁ t₂ : Fin d → ℚ} {ν : PMF (Exit (Answer a b c n))}

open LinftySVP.Algorithm (run_add run_one step_halt run_halted peak_le_initial_plus_twice_elapsed)
variable {F : ℕ}

def closedProgram (Z : Program) : Program := program 0 Z ++ [.halt]

theorem Complete.halt (e : Complete H Z T plan K l v B C L w D R h s ν)
    (stop : H[s.pc+(program s.pc Z).length]? = some .halt)
    (enough : totalTicks plan K v n d B s.pc Z.length a b c + 1 ≤ F) :
    run H F s = ν.map Rectangle.halted := by
  rw [e.physical.resume F (by omega),PMF.map]
  apply Flow.bind_on
  intro y hy
  obtain ⟨x,out,_⟩ := e.valid y hy
  have fetch : H[y.state.pc]? = some .halt := by rw [out.pc]; exact stop
  have bounded := e.physical.bounded y hy
  rw [show F-y.ticks = 1+(F-y.ticks-1) by omega,run_add,run_one,
    step_halt _ _ out.decoded.physical.live fetch,PMF.pure_bind]
  exact run_halted _ _ _ rfl

/-- This specification has no ghost exit labels in either observation. -/
structure Closed (Z : Program) (T : ℕ → ℕ) (l : Locations) (v : ℕ)
    (A : Spec.Basis d n) (t t₁ t₂ : Fin d → ℚ) (L : Bases) (w : ℕ)
    (D : Arrays n a b q) (R : Twice.Tables n a b c) (h : Coeff n) (s : State)
    (fee : ℕ) (μ : PMF State) : Prop where
  joint : μ.map (fun u => observe L n u.mem) =
    ((R.search h A t t₁ t₂ (Nat.two_pow_pos (block n))).law Z T).map
      (fun p => (Rectangle.indices p,R.decode h p))
  words : μ.map (fun u => read L n u.mem) =
    R.law h A t t₁ t₂ (Nat.two_pow_pos (block n)) Z T
  valid : ∀ u ∈ μ.support, u.halted = true ∧ u.time ≤ s.time + fee ∧ u.peak ≤ s.peak + 2*fee ∧
    Ready L l.pad w D R h u.mem ∧
    (∀ j, 257 ≤ j → j < l.pad → j ∉ rg L.dst n → u.mem j = s.mem j) ∧
    (∃ f : ℕ, u.mem 111 = (f : ℤ) ∧ l.pad ≤ f ∧ f ≤ Arena.maximum l a b c (2^block n) d v ∧
      ScheduleRAM.Sources (Arena.atOffset l f) (R.input (Twice.prepare A t t₁ t₂) h) u.mem) ∧
    (∃ p, Incumbent.TripleAt p u.mem ∧ read L n u.mem = R.decode h p ∧
      (u.mem 141 = 0 → p = Incumbent.fallback (R.input (Twice.prepare A t t₁ t₂) h)))

theorem Complete.closed (e : Complete H Z T plan K l v B (Twice.prepare A t t₁ t₂) L w D R h s ν)
    (wf : WellFormed s) (stop : H[s.pc+(program s.pc Z).length]? = some .halt)
    (enough : totalTicks plan K v n d B s.pc Z.length a b c + 1 ≤ F) :
    Closed Z T l v A t t₁ t₂ L w D R h s
      (totalTime plan K v n d B s.pc Z a b c l q w + 1) (run H F s) := by
  have full := e.halt stop enough
  constructor
  · rw [full,PMF.map_comp]
    exact e.observed
  · rw [full,PMF.map_comp]
    exact e.words
  · intro u hu
    have peak := peak_le_initial_plus_twice_elapsed H _ s u wf hu
    rw [full] at hu
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
    obtain ⟨x,out,_⟩ := e.valid y hy
    have fee : (Rectangle.halted y).time ≤ s.time + (totalTime plan K v n d B s.pc Z a b c l q w + 1) :=
      (Nat.add_le_add_right (e.paid y hy).1 1).trans_eq (Nat.add_assoc ..)
    refine ⟨rfl,fee,by omega,out.decoded.result.data,out.saved,out.frontier,
      x.value,out.decoded.result.selected,out.decoded.result.words,?_⟩
    change y.state.mem 141 = 0 → _
    intro zero
    exact (out.flag.resolve_right (fun h1 => by have := h1.1; omega)).2

theorem closed (fit : Fits plan ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (init : Start l v B (Twice.prepare A t t₁ t₂) L w D R h s)
    (base : s.pc = 0) (enough : totalTicks plan K v n d B 0 Z.length a b c + 1 ≤ F) :
    Closed Z T l v A t t₁ t₂ L w D R h s
      (totalTime plan K v n d B 0 Z a b c l q w + 1) (run (closedProgram Z) F s) := by
  have here : Guest.Placed (closedProgram Z) s.pc (program s.pc Z) := by
    rw [base]
    intro j hj
    rw [Nat.zero_add,closedProgram,List.getElem?_append_left hj]
  have stop : (closedProgram Z)[s.pc+(program s.pc Z).length]? = some .halt := by
    rw [base,Nat.zero_add,closedProgram,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  obtain ⟨_,e⟩ := execute_cleared fit calls rate init here
  have z := e.closed (F := F) init.search.well stop (by rw [base]; exact enough)
  rw [base] at z
  exact z

theorem closed_pairs (fit : Fits plan ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (A : Spec.Basis d n) (t t₁ t₂ : Fin d → ℚ) (h : Coeff n)
    (ps : List (Twice.Pair n)) (ys : List (Coeff n)) (hp : 0 < ps.length) (hy : 0 < ys.length)
    (base : s.pc = 0) :
    let C := Twice.prepare A t t₁ t₂
    let a := (Twice.keepRows (C.midRow h) ps).length
    let b := (Twice.keepRows C.diffRow ps).length
    let R := C.rectangle h ps ys (keep_pos (C.midRow h) hp) (keep_pos C.diffRow hp) hy
    ∀ {D : Arrays n a b q}, Start l v B C L w D R h s →
      totalTicks plan K v n d B 0 Z.length a b ys.length + 1 ≤ F →
      Closed Z T l v A t t₁ t₂ L w D R h s
        (totalTime plan K v n d B 0 Z a b ys.length l q w + 1) (run (closedProgram Z) F s) ∧
      (run (closedProgram Z) F s).map (fun u => some (read L n u.mem)) =
        Twice.pairsLaw A h t t₁ t₂ (Nat.two_pow_pos (block n)) ps ys Z T := by
  intro C a b R D init enough
  have e := closed fit calls rate init base enough
  refine ⟨e,?_⟩
  rw [pairs_law ps ys (keep_pos (C.midRow h) hp) (keep_pos C.diffRow hp) hy,← e.words,PMF.map_comp]
  rfl

#print axioms closedProgram
#print axioms Complete.halt
#print axioms closed
#print axioms closed_pairs

end CVPRelease.RecoverRows
