import ExactCVP.ReleaseMovePlanRun
import ExactCVP.ReleaseAfterDraw

/-!
# Real random bits to the first optional movement call

Every bin, signed multiple, residue and matrix arises from the same
paid tape. The declared frontier and tape length are entry descriptors.
-/
namespace CVPRelease.MoveDraw
open LinftySVP.Algorithm (Memory Program State WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main (Window lowered)
open RSA.RAM.Lib.Compose (mem_rg)
open TapeRAM CVPRelease.Flow

variable {B : Program} {n d H p q r : ℕ} {W : Window} {s : State}

def code (pc : ℕ) : Program := image tapeText pc ++ MovePlan.program (pc+15)

theorem length (pc : ℕ) : (code pc).length = 311 := by
  rw [code,List.length_append,image,MovePlan.program,LinftySVP.Algorithm.Structured.fragment_length,LinftySVP.Algorithm.Structured.fragment_length,
    tape_size,MovePlan.size]

structure Start (m : Memory) (p r q n H : ℕ) : Prop where
  tape : Args m p (NetTape.length n H)
  rank : m 210 = (n:ℤ)
  height : m 211 = (H:ℤ)
  src : m 212 = (p:ℤ)
  res : m 225 = (r:ℤ)
  matrix : m 226 = (q:ℤ)

theorem retained (l : MovePlan.Layout W p r q n H) (e : Start s.mem p r q n H)
    (gen : TapeRun W B s p (NetTape.length n H)) (x : NetTape.Tape n H) :
    MovePlan.Entry (tapeOut s x).mem p r q x := by
  have f := gen.call.frame (tapeLaw_mem x)
  have save (i : ℕ) (lo : 210 ≤ i) (hi : i ≤ 226) :
      (tapeOut s x).mem i = s.mem i := by
    apply f
    have := l.high
    simp only [tapeWrites, descriptors, writerRegs, Finset.mem_union,Finset.mem_insert,
      Finset.mem_singleton,mem_rg]
    omega
  exact ⟨⟨(save 210 le_rfl (by decide)).trans e.rank,(save 211 (by decide) (by decide)).trans e.height,
    (save 212 (by decide) (by decide)).trans e.src,gen.resident x⟩,
    (save 225 (by decide) (by decide)).trans e.res,(save 226 (by decide) le_rfl).trans e.matrix⟩

theorem next (A : Spec.Basis d n) (l : MovePlan.Layout W p r q n H)
    (e : Start s.mem p r q n H) (gen : TapeRun W B s p (NetTape.length n H))
    (site : At B (s.pc+15) (MovePlan.program (s.pc+15))) (x : NetTape.Tape n H) :
    let cap : Adaptive.Charge :=
      ⟨MovePlan.ticks n H,W.unit (s.pc+15+296) * MovePlan.ticks n H⟩
    ∃ z c, Adaptive.Move B (MovePlan.writes r q n) cap (tapeOut s x) z c ∧
      z.pc = s.pc + 311 ∧ MovePlan.Output A q z.mem (NetTape.prepare A H x) := by
  intro cap
  have pl : At B (tapeOut s x).pc (MovePlan.program (tapeOut s x).pc) := by
    rw [gen.call.pc]; exact site
  obtain ⟨z,c,move,pc,out,_⟩ :=
    MovePlan.placed A l (retained l e gen x) (gen.call.live x) pl
  rw [gen.call.pc] at pc move
  exact ⟨z,c,move,pc,out⟩

def ticks (n H : ℕ) := tapeTicks (NetTape.length n H) + MovePlan.ticks n H

def price (W : Window) (n H pc size : ℕ) :=
  W.unit size * tapeTicks (NetTape.length n H) + W.unit (pc+15+296)*MovePlan.ticks n H

theorem physical (A : Spec.Basis d n) (l : MovePlan.Layout W p r q n H)
    (e : Start s.mem p r q n H) (live : s.halted = false) (wf : WellFormed s)
    (pl : At B s.pc (code s.pc)) :
    ∃ μ : PMF (Exit (NetTape.Tape n H)),
      Segment B s (ticks n H) μ ∧ μ.map Exit.value = Draw.fairBits (NetTape.length n H) ∧
      μ.map (fun y => NetTape.prepare A H y.value) =
        (Draw.fairBits (NetTape.length n H)).map (NetTape.prepare A H) ∧
      ∀ y ∈ μ.support, y.state.pc = s.pc+311 ∧ WellFormed y.state ∧ y.state.halted = false ∧
        MovePlan.Output A q y.state.mem (NetTape.prepare A H y.value) ∧
        (y.state.mem 227 = 0 ↔ (NetTape.prepare A H y.value).query? = none) ∧
        SameOutside (tapeWrites p (NetTape.length n H) ∪ MovePlan.writes r q n) s.mem y.state.mem ∧
        y.state.time ≤ s.time + price W n H s.pc B.length ∧
        y.state.peak ≤ s.peak + 2*(y.state.time-s.time) := by
  unfold code at pl
  have gen := tape_run l.high l.front.fit e.tape live pl.left
  have rest := pl.right
  rw [image,LinftySVP.Algorithm.Structured.fragment_length,tape_size] at rest
  choose ret bill valid using next A l e gen rest
  have runAll := AfterDraw.complete gen.call (fun a => (valid a).1)
  refine ⟨_,runAll,?_,?_,?_⟩
  · rw [AfterDraw.marginal,tapeLaw_fair]
  · rw [AfterDraw.joint,PMF.map_comp,tapeLaw_fair]; rfl
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    obtain ⟨well,alive,fr,time,peak⟩ := AfterDraw.return_cost gen.call
      (fun a => (valid a).1) wf hx
    exact ⟨(valid x).2.1,well,alive,(valid x).2.2,(MovePlan.flag A _ _ (valid x).2.2).2,fr,time,peak⟩

#print axioms code
#print axioms physical
end CVPRelease.MoveDraw
