import ExactCVP.ReleaseLabelMaterialGather

namespace CVPRelease.LabelMaterial

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)
open RSA.Machine.Primitives (coinFree)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

variable {W : Window} {s z : Memory} {u r m n w : ℕ} {b : Bases}
  {A : IntTable u n} {h : Fin n → ℤ} {ids : Pairs r u}

variable {P : Program} {t : State} {L : ℕ}

/-- Each span is deterministic and paid, including the last loop exit. -/
structure Returned (W : Window) (L : ℕ) (P : Program) (t v : State) (len ticks : ℕ)
    (F : Finset ℕ) : Prop where
  result : run P ticks t = PMF.pure v
  pc : v.pc = t.pc+len
  live : v.halted = false
  bounds : LinftySVP.Algorithm.LinkedBounds.PrefixBounds P t ticks W.hi (W.env L).width
  time : v.time ≤ t.time + W.unit L * ticks
  writes : WritePrefix P t ticks F
  frame : ∀ k ≤ ticks, ∀ y ∈ (run P k t).support, SameOutside F t.mem y.mem

theorem placed {text : Text} {ticks : ℕ} {F : Finset ℕ} {post : Memory → Prop}
    (path : ExactRun W text t.mem z ticks F) (done : post z) (live : t.halted = false)
    (code : At P t.pc (fragment ctl (lowered text) t.pc)) (limit : t.pc+(lowered text).size ≤ L) :
    ∃ v, Returned W L P t v (lowered text).size ticks F ∧ post v.mem := by
  obtain ⟨v, pc, running, result, span, time, writes, frame⟩ :=
    path.placed (post := post) done P t rfl live code L limit
  exact ⟨v, ⟨span.run, pc, running, span.prefix, time, writes, frame⟩, result⟩

def gatherProgram (pc : ℕ) : Program := fragment ctl (lowered gatherText) pc

theorem gather_placed (l : GatherLayout W b u r n) (d : Input b A h ids t.mem)
    (ha : FitsTable w A) (hh : Fits w h) (hu : u.size ≤ (W.env 0).width)
    (wide : w+2 ≤ (W.env 0).width) (wn : n ≤ (W.env 0).width)
    (live : t.halted = false) (code : At P t.pc (gatherProgram t.pc)) (limit : t.pc+49 ≤ L) :
    ∃ v, Returned W L P t v 49 (gatherTicks r n) (gatherWrites b r n) ∧ Material b A h ids v.mem ∧
      ∀ k ≤ gatherTicks r n, ∀ y ∈ (run P k t).support, Input b A h ids y.mem := by
  obtain ⟨_, path, done⟩ := gather_exact l d ha hh hu wide wn
  obtain ⟨v, ret, post⟩ := placed (post := Material b A h ids) path done live code limit
  exact ⟨v, ret, post, fun k hk y hy => d.keep l (ret.frame k hk y hy)⟩

#print axioms gatherProgram
#print axioms gather_placed

end CVPRelease.LabelMaterial
