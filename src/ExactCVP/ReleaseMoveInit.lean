import ExactCVP.ReleaseMoveDraw
import ExactCVP.ReleaseNetTape
import ExactCVP.ReleaseMoveInitCases

/-!
# Movement draw starting with just the rank, height and tape base

* Link `code pc` at any absolute PC. It is the image of `fullText`.
  Its first 25 instructions are `program pc`. The next 311 instructions
  are exactly `MoveDraw.code (pc+25)`.
* `runs`, `prefixIn`, `placed` and `handoff` certify the prologue.
  `init_placed` exposes the registers, frame, counters and actual next PC.
* `physical` gives a returning probability segment. `complete` includes
  its state observation, cost, retained registers and external reply law.
* `Site.front_bounds`, `Site.tail_bounds`, `Site.during_front` and
  `Site.during_tail` give the machine bounds before the exact endpoints.
* `Boundary` contains physical tests with arbitrary old memory, including
  both zero parameters, a binary carry, padding, exhaustion and rejection.

The addresses, widths and time polynomials in the proofs are specifications.
No installer, precomputed stride, tape, logarithm or clean workspace is an
input to the linked fragment. The basis is a parameter of the interpretation.
-/

namespace CVPRelease.MoveInit

open LinftySVP.Algorithm (Memory Program State run space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered.Main (Text lowered ctl)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVPRelease.Flow (Segment Exit)
open CVP.Parameters (Cost)

variable {m : Memory} {P : Program} {s z : State} {d p n H : ℕ}

/-- Fixed text through the common, exact end of the random writer. -/
def frontText : Text := .seq text TapeRAM.tapeText

/-- One structured program, including the original plan and both branches. -/
def fullText : Text := .seq frontText MovePlan.text

/-- The entire prologue after relocation. Only jump targets depend on the PC.
The two unconditional transfers use the compiler's own control word. -/
theorem program_eq (pc : ℕ) : program pc =
    [.const 20 0, .add 20 211 20, .const 21 0,
     .jmpPos 20 (pc+6), .const 256 1, .jmpPos 256 (pc+12),
     .const 22 2, .ediv 20 20 22, .const 22 1, .add 21 21 22,
     .const 256 1, .jmpPos 256 (pc+3),
     .const 22 17, .add 22 211 22, .mul 23 210 22,
     .add 201 21 21, .add 201 201 211, .add 201 201 22, .add 201 201 23,
     .const 20 0, .add 200 212 20, .add 225 200 201, .add 226 225 210,
     .mul 20 210 210, .add 228 226 20] := rfl

/-- Even the static set of all possible destinations is just these ten cells. -/
theorem writes_exact (pc : ℕ) (m : Memory) :
    ((program pc).filterMap (writeTarget m)).toFinset = writes ∧ writes.card = 10 := by
  rw [program_eq]
  change ([20,20,21,256,22,20,22,21,256,22,22,23,201,201,201,201,20,200,225,226,20,228] :
    List ℕ).toFinset = writes ∧ writes.card = 10
  decide

theorem front_size : (lowered frontText).size = 40 := rfl

theorem full_size : (lowered fullText).size = 336 := by
  change (lowered frontText).size + (lowered MovePlan.text).size = 336
  rw [front_size,MovePlan.size]

theorem image_eq (pc : ℕ) : fragment ctl (lowered fullText) pc = code pc := by
  change fragment ctl (.seq (.seq (lowered text) (lowered TapeRAM.tapeText))
    (lowered MovePlan.text)) pc = _
  rw [LinftySVP.Algorithm.Structured.fragment_seq,LinftySVP.Algorithm.Structured.fragment_seq,List.append_assoc]
  rfl

theorem front_prefixIn (hp : 258 ≤ p) (e : Entry m p n H) :
    PrefixIn frontText m (frontTicks n H) (frontWrites p n H) := by
  obtain ⟨_,f,out⟩ := path (W := initWindow p n H) hp le_rfl e
  exact prefixIn_seq f.steps f.prefixIn
    (TapeRAM.tape_prefixIn hp (layout hp).front.fit out.tape)

/-- Recover the exact layout from the words that will be read by the draw. -/
theorem Ready.locations (a : Ready p n H m) (hp : 258 ≤ p) :
    MovePlan.Layout (window p n H) (m 212).toNat (m 225).toNat (m 226).toNat
      (m 210).toNat (m 211).toNat ∧
    m 200 = m 212 ∧ m 225 = m 200 + m 201 ∧ m 226 = m 225 + m 210 ∧
    m 228 = m 226 + m 210 * m 210 ∧ (m 228).toNat = (window p n H).hi := by
  constructor
  · simp only [a.src,a.res,a.matrix,a.rank,a.height,Int.toNat_natCast]
    exact layout hp
  · simp [a.tape.base,a.tape.len,a.src,a.rank,a.res,a.matrix,a.frontier,window,next,q,r]
    simp only [← Nat.cast_mul, ← Nat.cast_add, Int.toNat_natCast]

/-- A deterministic connector with the actual elapsed time as its charge. -/
theorem Execution.move (g : Execution P s z p n H) :
    Adaptive.Move P writes ⟨ticks H,cost p n H s.pc⟩ s z ⟨ticks H,z.time-s.time⟩ := by
  have mono := KernelRAM.elapsed (B := P) (k := ticks H) (t := s) (v := z)
    (by rw [g.toPlaced.returned]; simp)
  exact ⟨⟨g.toPlaced.returned,g.live,(Nat.add_sub_of_le mono).symm,g.toPlaced.trace.writes⟩,
    le_rfl,Nat.sub_le_iff_le_add'.mpr g.time⟩

/-- Raw register specification for a caller using the deterministic prologue alone. -/
theorem prologue (hp : 258 ≤ p) (rank : m 210 = (n : ℤ)) (height : m 211 = (H : ℤ))
    (base : m 212 = (p : ℤ)) :
    Runs (initWindow p n H) text m (7*H.size+19) writes (fun u =>
      MoveDraw.Start u p (p+NetTape.length n H) (p+NetTape.length n H+n) n H ∧
      u 21 = (NetTape.binBits H : ℤ) ∧ u 22 = ((H+17 : ℕ) : ℤ) ∧
      u 23 = (Residue.budget n H 1 : ℤ) ∧ u 228 = ((p+NetTape.length n H+n+n*n : ℕ) : ℤ) ∧
      SameOutside writes m u) ∧ PrefixIn text m (7*H.size+19) writes := by
  have e : Entry m p n H := ⟨rank,height,base⟩
  refine ⟨(runs hp e).result ?_,prefixIn hp e⟩
  exact fun _ fr a => ⟨a.toStart,a.bin,a.stride,a.budget,a.frontier,fr⟩

/-- Arrival at the unmodified draw in the same caller. High memory is
unchanged even in the tape, residue and matrix destinations at this point. -/
theorem init_placed (hp : 258 ≤ p) (e : Entry s.mem p n H) (live : s.halted = false)
    (site : At P s.pc (code s.pc)) :
    ∃ z, Execution P s z p n H ∧ run P (7*H.size+19) s = PMF.pure z ∧
      z.pc = s.pc+25 ∧ z.halted = false ∧ At P z.pc (MoveDraw.code z.pc) ∧
      MovePlan.Layout (window p n H) p (r p n H) (q p n H) n H ∧
      MoveDraw.Start z.mem p (r p n H) (q p n H) n H ∧ z.mem 228 = (next p n H : ℤ) ∧
      SameOutside writes s.mem z.mem ∧ WritePrefix P s (ticks H) writes ∧
      (∀ a, 100 ≤ a → a < 200 → z.mem a = s.mem a) ∧
      (∀ a ≥ 257, z.mem a = s.mem a) ∧
      z.time ≤ s.time + initTimePoly p.size n.size H.size s.pc.size ∧
      z.peak ≤ max s.peak (space s.mem + initSpacePoly p.size n.size H.size s.pc.size) ∧
      ∀ extra, run P (ticks H+extra) s = run P extra z := by
  obtain ⟨z,g,pc,on,l,a,atDraw⟩ := handoff hp e live site
  have seen : z ∈ (run P (ticks H) s).support := by rw [g.toPlaced.returned]; simp
  obtain ⟨_,_,fr,bank,high⟩ := g.during le_rfl seen
  obtain ⟨tm,_,pk⟩ := g.polynomial le_rfl seen
  exact ⟨z,g,g.toPlaced.returned,pc,on,atDraw,l,a,g.result.frontier,fr,g.toPlaced.trace.writes,
    bank,high,tm,pk,g.resume⟩

/-- The complete physical draw and its probability consumer. The reply
distribution is applied to the request reconstructed from returned memory.
The caller resumes at the end of the image with the actual unused fuel. -/
theorem complete (A : Spec.Basis d n) (hp : 258 ≤ p)
    (rank : s.mem 210 = (n : ℤ)) (height : s.mem 211 = (H : ℤ)) (base : s.mem 212 = (p : ℤ))
    (live : s.halted = false) (atCode : At P s.pc (code s.pc)) :
    ∃ μ : PMF (Exit (NetTape.Tape n H)), DrawRun P s p A H μ ∧
      Segment P s (totalTicks n H) μ ∧ μ.map Exit.value = Draw.fairBits (NetTape.length n H) ∧
      (μ.map Exit.state).map (fun t => readPlan A t.mem) =
        (Draw.fairBits (NetTape.length n H)).map (NetTape.prepare A H) ∧
      (∀ (S : Program) (T : Cost),
        ((μ.map Exit.state).bind fun t => NetTape.answer (Rect.replies S T) (readPlan A t.mem)) =
          Weak.draw A S T H) ∧
      ∀ y ∈ μ.support, y.state.pc = s.pc+336 ∧ y.state.halted = false ∧
        Saved p n H y.state.mem ∧ TapeRAM.Resident y.state.mem p y.value ∧
        MovePlan.Output A (q p n H) y.state.mem (NetTape.prepare A H y.value) ∧
        (y.state.mem 227 = 0 ↔ (NetTape.prepare A H y.value).query? = none) ∧
        SameOutside (totalWrites p n H) s.mem y.state.mem ∧
        (∀ a, 100 ≤ a → a < 200 → y.state.mem a = s.mem a) ∧
        (∀ a, 257 ≤ a → (a < p ∨ next p n H ≤ a) → y.state.mem a = s.mem a) ∧
        y.ticks ≤ 7*H.size + 19 + drawTickPoly n H ∧
        y.state.time ≤ s.time + timePoly p.size n.size H.size s.pc.size n H ∧
        y.state.peak ≤ TapeRAM.baseline s + 2*timePoly p.size n.size H.size s.pc.size n H ∧
        space y.state.mem ≤ TapeRAM.baseline s + 2*timePoly p.size n.size H.size s.pc.size n H := by
  obtain ⟨μ,g⟩ := physical A hp ⟨rank,height,base⟩ live atCode
  refine ⟨μ,g,g.segment,g.fair,g.law,g.weak,?_⟩
  intro y hy
  have h := g.paths y hy
  obtain ⟨pc,alive,out,_,flag⟩ := h.result
  exact ⟨pc,alive,h.stored.1,h.stored.2,out,flag,h.frame,h.preserved.1,h.preserved.2,
    g.polynomial hy⟩

#print axioms reserve
#print axioms measure
#print axioms publish
#print axioms count
#print axioms text
#print axioms program
#print axioms frontText
#print axioms fullText
#print axioms code
#print axioms link
#print axioms readPlan
#print axioms program_eq
#print axioms writes_exact
#print axioms deterministic
#print axioms full_size
#print axioms totalWidth_le
#print axioms totalTicks_le
#print axioms image_eq
#print axioms front_prefixIn
#print axioms Ready.locations
#print axioms Execution.move
#print axioms prologue
#print axioms init_placed
#print axioms complete

end CVPRelease.MoveInit
