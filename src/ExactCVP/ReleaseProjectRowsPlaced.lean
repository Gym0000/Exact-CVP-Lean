import ExactCVP.ReleaseProjectRowsCost

/-! # The two calls, exact bill and first return in an arbitrary host -/

namespace CVPRelease.ProjectRows

open LinftySVP.Algorithm (Memory State Program bits addressBits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagLayout (Bases Layout Header)
open GramCore (Data Column)
open GramRebase (projected scale)
open Edge (ExactRun)
open CVP.Parameters (Schedule)

variable {a : Bases} {c : Schedule} {L m n k w : ℕ} {D : ℤ}
    {X : Data m n} {y : Column m} {u v : Memory} {W : Window}
open LinftySVP.Algorithm (WellFormed)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)

variable {P : Program} {s z : State} {hn : n ≤ m}

/-- Real intermediate states in the caller, including the output of the
cut before any part of its last column is reused. -/
structure Calls (W : Window) (P : Program) (s z : State) (a : Bases)
    (X : Data m n) (y : Column m) (D : ℤ) (k w : ℕ) (hn : n ≤ m)
    (b d e f : State) : Prop where
  memory : Stages W a X y D k w hn s.mem b.mem d.mem e.mem f.mem z.mem
  setup : run P 5 s = PMF.pure b
  first : b.pc = s.pc+5 ∧ b.halted = false ∧ At P b.pc (CutGram.cutProgram b.pc)
  cut : run P (CutGram.ticks m n k) b = PMF.pure d
  middle : d.pc = s.pc+91 ∧ d.halted = false
  adapt : run P 4 d = PMF.pure e
  second : e.pc = s.pc+95 ∧ e.halted = false ∧ At P e.pc (ColumnRAM.transposeCode e.pc)
  transpose : run P (ColumnRAM.transposeTicks (n-k) m) e = PMF.pure f
  last : f.pc = s.pc+128 ∧ f.halted = false
  publish : run P 4 f = PMF.pure z

private theorem segment {t : Text} {j : ℕ} {E : Finset ℕ}
    (path : ExactRun W t v u j E) (before : s.mem = v) (live : s.halted = false)
    (here : At P s.pc (fragment ctl (lowered t) s.pc)) :
    ∃ z, z.mem = u ∧ z.pc = s.pc+(lowered t).size ∧ z.halted = false ∧
      run P j s = PMF.pure z := by
  obtain ⟨z, mem, pc, alive, cert⟩ := path.steps s before
  exact ⟨z, mem, pc, alive live, (cert P live here _ le_rfl).run⟩

theorem Stages.calls {b d e f : Memory}
    (h : Stages W a X y D k w hn s.mem b d e f z.mem)
    (live : s.halted = false) (here : At P s.pc (program s.pc))
    (law : run P (ticks m n k) s = PMF.pure z) :
    ∃ b d e f, Calls W P s z a X y D k w hn b d e f := by
  change At P s.pc (fragment ctl (lowered (.seq (block cutOps)
    (.seq CutGram.cutText (.seq (block suffixOps)
      (.seq ColumnRAM.transposeText (block exportOps)))))) s.pc) at here
  obtain ⟨s₁, m₁, p₁, l₁, start⟩ := segment h.setup rfl live here.first
  have cutAt : At P s₁.pc (CutGram.cutProgram s₁.pc) := by
    rw [p₁]
    exact here.second.first
  obtain ⟨s₂, m₂, p₂, l₂, cut⟩ := segment h.cut m₁ l₁ cutAt
  have prepAt : At P s₂.pc (GramRAM.code (block suffixOps) s₂.pc) := by
    rw [p₂, p₁]
    exact here.second.second.first
  obtain ⟨s₃, m₃, p₃, l₃, prep⟩ := segment h.prepare m₂ l₂ prepAt
  have copyAt : At P s₃.pc (ColumnRAM.transposeCode s₃.pc) := by
    rw [p₃, p₂, p₁]
    exact here.second.second.second.first
  obtain ⟨s₄, m₄, p₄, l₄, copy⟩ := segment h.transpose m₃ l₃ copyAt
  rw [ticks, run_add, start, PMF.pure_bind, run_add, cut, PMF.pure_bind,
    run_add, prep, PMF.pure_bind, run_add, copy, PMF.pure_bind] at law
  refine ⟨s₁, s₂, s₃, s₄, ?_, start, ⟨p₁, l₁, cutAt⟩, cut, ⟨?_, l₂⟩, prep,
    ⟨?_, l₃, copyAt⟩, copy, ⟨?_, l₄⟩, law⟩
  · rw [m₁, m₂, m₃, m₄]
    exact h
  · rw [p₂, p₁]; rfl
  · rw [p₃, p₂, p₁]; rfl
  · rw [p₄, p₃, p₂, p₁]; rfl

/-- All host properties concern a single execution and a single return state. -/
structure Execution (P : Program) (s z : State) (a : Bases) (X : Data m n) (y : Column m)
    (D : ℤ) (k w : ℕ) (hn : n ≤ m) : Prop where
  path : ExactRun (window a m n k w) projectText s.mem z.mem (ticks m n k) (writes a m n k)
  placed : GramRAM.Placed (window a m n k w) P s z projectText (ticks m n k)
    (writes a m n k) (Output a X y D k)
  bill : DenomRAM.Billed P s z (ticks m n k)
  before : ∀ j < ticks m n k, ∀ v ∈ (run P j s).support, s.pc ≤ v.pc ∧ v.pc < s.pc+132
  calls : ∃ b d e f, Calls (window a m n k w) P s z a X y D k w hn b d e f

/-- Physical placement needs neither a clean output interval nor a bound
on the incoming clock, the incoming peak or the rest of the caller. -/
theorem physical (header : Header c L m n D a k s.mem) (lay : Layout L m n a)
    (data : GramRAM.Packed s.mem a.cols X y) (hk : k < n) (hn : n ≤ m)
    (ind : LinearIndependent ℚ (GramCore.basis X).col)
    (small : GramRAM.Small w X y) (denBits : bits D ≤ w)
    (live : s.halted = false) (here : At P s.pc (program s.pc)) :
    ∃ z, Execution P s z a X y D k w hn := by
  obtain ⟨b, d, e, f, u, h⟩ := stages header lay data hk hn ind small denBits
  obtain ⟨z, mem, pc, alive, span⟩ := h.path.steps s rfl
  subst u
  have path := h.path
  have host : GramRAM.Placed (window a m n k w) P s z projectText (ticks m n k)
      (writes a m n k) (Output a X y D k) :=
    ⟨pc, alive live, h.result, path.frame, path.writes P s rfl live here, span P live here⟩
  exact ⟨z, path, host, QueryRAM.billed path clean live here host.run_eq host.live,
    fun _ hj _ hv => Decode.confined path.steps live here hj hv, h.calls live here host.run_eq⟩

namespace Execution

variable (h : Execution P s z a X y D k w hn)
include h

theorem law : run P (ticks m n k) s = PMF.pure z := h.placed.run_eq
theorem pc : z.pc = s.pc+132 := h.placed.pc
theorem live : z.halted = false := h.placed.live
theorem result : Output a X y D k z.mem := h.placed.result
theorem frame : SameOutside (writes a m n k) s.mem z.mem := h.placed.frame
theorem bounds : PrefixBounds P s (ticks m n k) (frontier a m n k)
    ((window a m n k w).env (s.pc+132)).width :=
  (h.placed.span _ le_rfl).prefix

theorem time : z.time ≤ s.time + fee a m n k w s.pc := by
  rw [fee_eq]
  exact h.placed.time_bound le_rfl

theorem time_poly (hk : k ≤ n) :
    z.time ≤ s.time + 6800 * (m+n+w+a.free.size+s.pc.size+9)^7 :=
  h.time.trans (Nat.add_le_add_left (fee_poly hk) _)

theorem peak (wf : WellFormed s) : z.peak ≤ s.peak + 2 * fee a m n k w s.pc := by
  rw [fee_eq]
  exact h.placed.peak_bound le_rfl wf

theorem resume (fuel : ℕ) : run P (ticks m n k + fuel) s = run P fuel z := by
  rw [run_add, h.law, PMF.pure_bind]

theorem frames (lay : Layout L m n a) (hk : k < n) {j : ℕ} {x : State}
    (hj : j ≤ ticks m n k) (hx : x ∈ (run P j s).support) :
    x.halted = false ∧ SameOutside (writes a m n k) s.mem x.mem ∧
    Preserved a m n k s.mem x.mem ∧
    ∀ i, x.mem i = s.mem i ∨ bits (x.mem i) ≤ fee a m n k w s.pc := by
  have fr := h.placed.frame_at hj hx
  exact ⟨h.placed.live_at hj hx, fr, preserved lay hk fr,
    fun i => (QueryRAM.prefix_word h.law h.time hj hx i).2⟩

end Execution

#print axioms Stages.calls
#print axioms physical
#print axioms Execution.time_poly
#print axioms Execution.frames
#print axioms Execution.peak
#print axioms Execution.resume
end CVPRelease.ProjectRows
