import ExactCVP.ReleaseBucketJointTrace

/-! # One stopped segment with a uniform draw and deterministic readback -/

namespace CVPRelease.BucketJoint

open LinftySVP.Algorithm (Memory State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Coeff)
open BucketDraw (Sample k len ep xp l r h j out)
open FlexBucket (request selected emitted pairedIDs stable overflow)
open Pilot

open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open BucketDraw (ticks)

variable {n b p Q i : ℕ} {xs : List (Coeff n)} {φ : Sample xs.length n}
    {P : Program} {s v t : State}

/-- The exact mathematical draw is carried together with its own
return state and its own instruction count. -/
noncomputable def exits {u n : ℕ} (finish : Sample u n → State)
    (duration : Sample u n → ℕ) : PMF (Flow.Exit (Sample u n)) :=
  (Truncate.uniform (Sample u n)).map fun a => ⟨a,finish a,duration a⟩

/-- All inputs are caller data. The old contents of the entire free
interval and all other registers are arbitrary. -/
structure Input (b p Q : ℕ) (xs : List (Coeff n)) (m : Memory) : Prop where
  pos : 0 < xs.length
  lo : 258 ≤ b
  sep : b + xs.length*n ≤ p
  entry : BucketDraw.Entry m xs.length n Q b p
  rows : Edge.TableAt m b xs.get

theorem Input.high (h : Input b p Q xs s.mem) : 258 ≤ p :=
  h.lo.trans ((Nat.le_add_right ..).trans h.sep)

abbrev First (P : Program) (s : State) (p Q : ℕ) (xs : List (Coeff n))
    (start : Sample xs.length n → State) :=
  TapeRAM.Call (win p Q xs) P s (ticks xs.length n) 50
    (BucketDraw.writes xs.length n p) (Truncate.uniform (Sample xs.length n)) start

/-- The factorization retains the exact physical boundary state. -/
structure Path (P : Program) (s : State) (b p Q : ℕ) (xs : List (Coeff n))
    (start finish : Sample xs.length n → State) (duration : Sample xs.length n → ℕ) : Prop where
  input : Input b p Q xs s.mem
  first : First P s p Q xs start
  draw : ∀ a, BucketDraw.Returned s xs.length n Q b p a (start a)
  tail : ∀ a, Tail P p Q xs a (start a) (finish a) (duration a)

theorem path (h : Input b p Q xs s.mem) (live : s.halted = false)
    (place : At P s.pc (program s.pc)) :
    ∃ start finish duration, Path P s b p Q xs start finish duration := by
  obtain ⟨_,ret,phys⟩ := BucketDraw.physical_run (w := win p Q xs)
    (fits_draw h.pos h.high) h.pos h.entry live (split place).1
  have drawn := phys.returned h.high h.entry
  choose duration finish after using
    fun a => tail_placed h.pos h.lo h.sep h.rows place (drawn a)
  exact ⟨ret ∘ BucketDraw.encode,finish,duration,h,phys.sample_call,drawn,after⟩

variable {start finish : Sample xs.length n → State} {duration : Sample xs.length n → ℕ}

def total {u n : ℕ} (duration : Sample u n → ℕ) (a : Sample u n) :=
  ticks u n + duration a

namespace Path
variable (runPath : Path P s b p Q xs start finish duration)
include runPath

theorem paid (a : Sample xs.length n) :
    Paid P s b p Q xs a (finish a) (total duration a) :=
  BucketJoint.paid runPath.input.pos runPath.input.lo runPath.input.sep runPath.input.entry
    runPath.input.rows (runPath.draw a) (runPath.first.physical (Truncate.mem_uniform a))
    (runPath.first.time a) (runPath.tail a)

/-- Resume each realized exit for the remainder of the caller's budget.
No padding transitions are executed by the fragment. -/
theorem resume (N : ℕ) (large : fuel xs.length n Q ≤ N) :
    run P N s = (Truncate.uniform (Sample xs.length n)).bind
      fun a => run P (N-total duration a) (finish a) := by
  have available : ticks xs.length n ≤ N :=
    (Nat.le_add_right ..).trans ((fuel_le runPath.input.pos Q).trans large)
  conv_lhs => rw [← Nat.add_sub_of_le available, runPath.first.resume]
  apply Flow.bind_on
  intro a _
  have full := (runPath.paid a).uniform_bounds.1.trans large
  unfold total at full ⊢
  have eq : N - ticks xs.length n =
      duration a + (N - (ticks xs.length n + duration a)) := by omega
  rw [eq, LinftySVP.Algorithm.run_add, (runPath.tail a).ret.result, PMF.pure_bind]

theorem segment :
    Flow.Segment P s (fuel xs.length n Q) (exits finish (total duration)) := by
  constructor
  · intro x hx
    obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    exact (runPath.paid a).uniform_bounds.1
  · intro x hx
    obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    exact (runPath.paid a).physical
  · intro N hn
    rw [exits, PMF.bind_map]
    exact runPath.resume N hn

end Path

/-- A single law, indexed by the draw that can also be decoded from the
final memory. Duration and counters remain coupled to the occurrence list. -/
structure Joint (P : Program) (s : State) (b p Q : ℕ) (xs : List (Coeff n))
    (μ : PMF (Flow.Exit (Sample xs.length n))) : Prop where
  segment : Flow.Segment P s (fuel xs.length n Q) μ
  uniform : μ.map Flow.Exit.value = Truncate.uniform (Sample xs.length n)
  law : μ.map (fun x => observe xs.length n x.state) =
    (Truncate.uniform (Sample xs.length n)).map (reference p Q xs)
  supported : ∀ x ∈ μ.support, Paid P s b p Q xs x.value x.state x.ticks
  exactPath : ∃ start finish duration, Path P s b p Q xs start finish duration ∧
    μ = exits finish (total duration)

theorem Path.joint (d : Path P s b p Q xs start finish duration) :
    Joint P s b p Q xs (exits finish (total duration)) := by
  refine ⟨d.segment,?_,?_,?_,start,finish,duration,d,rfl⟩
  · rw [exits, PMF.map_comp]
    exact PMF.map_id _
  · rw [exits, PMF.map_comp]
    apply congrArg (PMF.map · (Truncate.uniform (Sample xs.length n)))
    funext a
    exact (d.paid a).view
  · intro x hx
    obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    exact d.paid a

theorem joint (h : Input b p Q xs s.mem) (live : s.halted = false)
    (place : At P s.pc (program s.pc)) :
    ∃ μ, Joint P s b p Q xs μ := by
  obtain ⟨_,_,_,d⟩ := path h live place
  exact ⟨_,d.joint⟩

namespace Joint
variable {μ : PMF (Flow.Exit (Sample xs.length n))} (d : Joint P s b p Q xs μ)
include d

theorem realize (a : Sample xs.length n) :
    ∃ x ∈ μ.support, x.value = a ∧ Paid P s b p Q xs a x.state x.ticks := by
  have mem := Truncate.mem_uniform a
  rw [← d.uniform] at mem
  obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp mem
  exact ⟨x,hx,rfl,d.supported x hx⟩

/-- The ordered positions and both flags are in the same pushforward
as the original sample, including when there are no output words. -/
theorem graph :
    μ.map (fun x => (x.value, R.Check.readWords x.state.mem, overflow x.state.mem)) =
      (Truncate.uniform (Sample xs.length n)).map
        (fun a => (a, (reference p Q xs a).words, (reference p Q xs a).overflow)) := by
  obtain ⟨_,_,_,r,rfl⟩ := d.exactPath
  rw [exits, PMF.map_comp]
  apply congrArg (PMF.map · (Truncate.uniform (Sample xs.length n)))
  funext a
  simp only [Function.comp_apply, (r.paid a).output.result.words,
    (r.paid a).output.result.exceeded]
  rfl

theorem via_pointers :
    μ.map (fun x => BucketDraw.readDesc xs.length n x.state) =
      Truncate.uniform (Sample xs.length n) := by
  obtain ⟨_,finish,_,r,rfl⟩ := d.exactPath
  rw [exits, PMF.map_comp]
  change PMF.map (fun a => BucketDraw.readDesc xs.length n (finish a)) _ = _
  simp_rw [fun a => (r.paid a).draw]
  exact PMF.map_id _

end Joint

#print axioms path
#print axioms Path.paid
#print axioms Path.resume
#print axioms Path.segment
#print axioms joint
#print axioms Joint.realize
#print axioms Joint.graph
#print axioms Joint.via_pointers

end CVPRelease.BucketJoint
