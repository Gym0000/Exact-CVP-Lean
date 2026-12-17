import ExactCVP.ReleaseEndLeafLevel

/-! # Passing the actual coefficient vector to a following computation -/

namespace CVPRelease.EndLeaf

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber CVPBase RationalChart
open PickRow (Prepared Bases)

open TapeRAM (tapeTicks tapeOut tapeLaw baseline)
open CVPRelease.Flow (Exit Segment)

variable {d r D k p dst H Y : ℕ} {q : Request d r D k} {a : Bases}
    {s : State} {P : Program} {ret : Sample q → State} {rev : Sample q → ℕ}

/-- Erase the random label only after reading the vector from physical
memory. Keep the whole state and the realized tick count together. -/
def mark {α : Type} (n dst : ℕ) (x : Exit α) : Exit (Fin n → ℤ) :=
  ⟨observe n dst x.state,x.state,x.ticks⟩

noncomputable def exits (q : Request d r D k) (s : State) (dst : ℕ)
    (ret : Sample q → State) (rev : Sample q → ℕ) :=
  (joint q s ret rev).map (mark (15*d+r) dst)

/-- The consumer receives a genuine stopping segment marked by the
returned coefficients. Its marginal is the prepared reader distribution. -/
theorem FreshExecution.consumer (e : FreshExecution P s q a p dst H Y ret rev) :
    let law := exits q s dst ret rev
    let bound := freshCap q a p dst s.pc H Y
    Segment P s bound.ticks law ∧
    law.map Exit.value = (tapeLaw q.reader.count).map (q.reader.read q.M) ∧
    ∀ x ∈ law.support, x.state.pc = s.pc+539 ∧ x.state.halted = false ∧
      WordsAt x.state.mem dst (vw x.value) ∧
      x.state.mem 214 = (dst : ℤ) ∧ x.state.mem 210 = ((15*d+r : ℕ) : ℤ) ∧
      SameOutside (freshWrites q a dst) s.mem x.state.mem ∧
      x.state.time ≤ s.time+bound.time ∧ x.state.peak ≤ baseline s + 2*bound.time ∧
      ∃ t : Sample q, x.value = q.reader.read q.M t ∧
        Pilot.B.Tagged x.state.mem a.src (List.ofFn t) ∧
        Output (q.withTape t) a p dst H Y x.state.mem := by
  intro law bound
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    exact e.segment.bounded y hy
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    exact e.segment.physical y hy
  · intro n hn
    rw [e.segment.resume n hn,show law = exits q s dst ret rev from rfl,exits,PMF.bind_map]
    rfl
  · rw [show law = exits q s dst ret rev from rfl,exits,PMF.map_comp]
    exact e.law
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    obtain ⟨t,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    obtain ⟨_,_,pc,live,out,fr,time,peak,_⟩ := e.returned t
    exact ⟨pc,live,CenterRAM.coord_fields.mpr (fun _ => rfl),out.args.dest,out.args.rows,
      fr,time,peak,t,funext out.all,out.tape,out⟩

/-- A later consumer can take a variable number of steps on the marked
state. Its segment starts at the exact clock, PC, memory and peak above. -/
theorem FreshExecution.then_segment {α : Type} {B : ℕ}
    (e : FreshExecution P s q a p dst H Y ret rev)
    (next : Exit (Fin (15*d+r) → ℤ) → PMF (Exit α))
    (go : ∀ x ∈ (exits q s dst ret rev).support,
      x.state.pc = s.pc+539 → x.state.halted = false → WordsAt x.state.mem dst (vw x.value) →
      x.state.mem 214 = (dst : ℤ) → x.state.mem 210 = ((15*d+r : ℕ) : ℤ) →
      Segment P x.state B (next x)) :
    Segment P s ((freshCap q a p dst s.pc H Y).ticks + B)
      (Flow.sequence (exits q s dst ret rev) next) := by
  obtain ⟨seg,_,post⟩ := e.consumer
  apply seg.seq
  intro x hx
  obtain ⟨pc,live,words,dest,dim,_⟩ := post x hx
  exact go x hx pc live words dest dim

/-- A deterministic consumer can also be attached directly by Compose.Runs.
No part of the output is injected into the caller after return. -/
theorem then_runs {c : Prepared d r D k} {m : Memory} {t : Text} {count : ℕ}
    {E : Finset ℕ} {post : Memory → Prop}
    (b : Layout c a p dst) (hq : 0 < c.Q) (hn : 0 < c.nOrig)
    (hy : c.leaf.Small Y) (fields : PickRow.Chart c.leaf H) (h : Input c a p dst m)
    (go : ∀ u, SameOutside (writes a dst (15*d+r) k) m u →
      Output c a p dst H Y u → Runs (window c a p dst H Y) t u count E post) :
    Runs (window c a p dst H Y) (.seq text t) m
      (steps (15*d+r) c.leaf.p (ScalarBounds.bits c.xs.length) H Y + count)
      (writes a dst (15*d+r) k ∪ E) post :=
  (runs b hq hn hy fields h).seq go

#print axioms FreshExecution.consumer
#print axioms FreshExecution.then_segment
#print axioms then_runs

end CVPRelease.EndLeaf
