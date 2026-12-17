import ExactCVP.ReleaseBucketJointFrame

/-! # Physical paths and prices for variable-duration returns -/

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

/-- The two deterministic fragments use the same physical memory as the
draw return. The prefix ends at their own actual return, before any caller
instruction, including when the emission loop has been skipped. -/
structure Tail (P : Program) (p Q : ℕ) (xs : List (Coeff n)) (φ : Sample xs.length n)
    (v t : State) (i : ℕ) : Prop where
  bound : i ≤ tailFuel xs.length n (emitted Q φ xs)
  exactRun : Edge.ExactRun (win p Q xs) suffix v.mem t.mem i (tailWrites p Q xs φ)
  ret : LabelMaterial.Returned (win p Q xs) P.length P v t 273 i (tailWrites p Q xs φ)
  silent : BucketDraw.Silent P v i
  output : Output p Q xs φ t.mem

theorem check_seq (a b : Text) (pc : ℕ) :
    (TapeRAM.image (.seq a b) pc).all BucketDraw.deterministic =
      ((TapeRAM.image a pc).all BucketDraw.deterministic &&
        (TapeRAM.image b (pc+(lowered a).size)).all BucketDraw.deterministic) := by
  change (fragment ctl (.seq (lowered a) (lowered b)) pc).all _ = _
  rw [LinftySVP.Algorithm.Structured.fragment_seq, List.all_append]
  rfl

theorem suffix_static (pc : ℕ) :
    (TapeRAM.image suffix pc).all BucketDraw.deterministic = true := by
  rw [suffix, R.workText, check_seq, check_seq, check_seq]
  simp only [Bool.and_eq_true]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem tail_placed (pos : 0 < xs.length) (lo : 258 ≤ b) (sep : b + xs.length*n ≤ p)
    (rows : Edge.TableAt s.mem b xs.get) (place : At P s.pc (program s.pc))
    (d : BucketDraw.Returned s xs.length n Q b p φ v) :
    ∃ i t, Tail P p Q xs φ v t i := by
  obtain ⟨z,i,steps,hi,hz,fr,pre⟩ := suffix_run pos lo sep (handoff lo sep rows d)
  have ex : BucketDraw.Exact (win p Q xs) suffix v.mem i (tailWrites p Q xs φ) (· = z) :=
    ⟨z, steps, rfl, fr, pre⟩
  have atTail : At P v.pc (TapeRAM.image suffix v.pc) := by
    rw [d.pc]
    change At P s.pc (fragment ctl (.seq (lowered BucketDraw.code) (lowered suffix)) s.pc) at place
    exact place.second
  have silent := ex.silent (by rw [suffix_size]; decide) (suffix_static _) d.live atTail
  obtain ⟨t,leg,eq⟩ := ex.placed (by rw [suffix_size]; decide) d.live atTail
  subst z
  exact ⟨i,t,hi,⟨steps,fr,pre⟩,
    ⟨leg.span.run,leg.pc,leg.live,leg.span.prefix,leg.span.time,leg.writes,
      fun a ha y hy => leg.writes.frame a ha y hy⟩, silent,hz⟩

/-- Per-draw price using just the number emitted. -/
def charge (p Q L : ℕ) (xs : List (Coeff n)) (e : ℕ) :=
  cost xs.length n p Q (ParityRows.magnitudeWidth xs.get) L e

/-- A return includes the readback from descriptors and the complete
joint observation. The high frame is relative to the raw entry state. -/
structure Returned (s : State) (b p Q : ℕ) (xs : List (Coeff n))
    (φ : Sample xs.length n) (t : State) (a : ℕ) : Prop where
  high : 258 ≤ p
  pc : t.pc = s.pc+323
  live : t.halted = false
  bound : a ≤ fuel xs.length n (emitted Q φ xs)
  output : Output p Q xs φ t.mem
  frame : Frame b p Q xs φ s.mem t.mem
  tape : TapeRAM.Resident t.mem p (BucketDraw.encode φ)
  draw : BucketDraw.readDesc xs.length n t = φ
  view : observe xs.length n t = reference p Q xs φ

/-- The state and clock are linked to both the random prefix and its own
deterministic continuation. The cost uses the actual program length. -/
structure Paid (P : Program) (s : State) (b p Q : ℕ) (xs : List (Coeff n))
    (φ : Sample xs.length n) (t : State) (a : ℕ) : Prop extends Returned s b p Q xs φ t a where
  time : t.time ≤ s.time + charge p Q P.length xs (emitted Q φ xs)
  via : ∃ v i, a = ticks xs.length n + i ∧ v ∈ (run P (ticks xs.length n) s).support ∧
    BucketDraw.Returned s xs.length n Q b p φ v ∧ Tail P p Q xs φ v t i

theorem paid (pos : 0 < xs.length) (lo : 258 ≤ b) (sep : b + xs.length*n ≤ p)
    (entry : BucketDraw.Entry s.mem xs.length n Q b p)
    (rows : Edge.TableAt s.mem b xs.get)
    (d : BucketDraw.Returned s xs.length n Q b p φ v)
    (hv : v ∈ (run P (ticks xs.length n) s).support)
    (time : v.time ≤ s.time + (win p Q xs).unit P.length * ticks xs.length n)
    (tail : Tail P p Q xs φ v t i) :
    Paid P s b p Q xs φ t (ticks xs.length n + i) := by
  have tape := keep_tape (by omega : 258 ≤ p) d.tape tail.exactRun.frame
  have eq := readback tail.output tape
  have bound := (Nat.add_le_add_left tail.bound (ticks xs.length n)).trans (fuel_le pos _)
  have price := charge_le (p := p) (Q := Q) (w := ParityRows.magnitudeWidth xs.get)
    (L := P.length) bound
  refine ⟨⟨by omega,by rw [tail.ret.pc, d.pc, Nat.add_assoc], tail.ret.live, bound,
    tail.output, frame lo sep entry rows (d.frame.union_trans tail.exactRun.frame),
    tape,eq.1,eq.2⟩, ?_, v,i,rfl,hv,d,tail⟩
  unfold charge
  rw [Nat.mul_add] at price
  exact tail.ret.time.trans ((Nat.add_le_add_right time _).trans
    (by rw [Nat.add_assoc]; exact Nat.add_le_add_left price _))

namespace Paid

variable {a : ℕ} (d : Paid P s b p Q xs φ t a)
include d

theorem physical : t ∈ (run P a s).support := by
  obtain ⟨v,i,rfl,hv,_,tail⟩ := d.via
  rw [LinftySVP.Algorithm.run_add]
  exact (PMF.mem_support_bind_iff ..).mpr ⟨v,hv,by rw [tail.ret.result]; simp⟩

theorem uniform_bounds : a ≤ fuel xs.length n Q ∧
    t.time ≤ s.time + charge p Q P.length xs Q := by
  have le : emitted Q φ xs ≤ Q := (emitted_bound φ).trans (min_le_right ..)
  exact ⟨d.bound.trans (fuel_mono le), d.time.trans (Nat.add_le_add_left (cost_mono le) _)⟩

/-- The comparison reads the full count. There is no charge proportional
to it when it exceeds the numeric quota, even if the quota is zero. -/
theorem rejection (reject : t.mem 215 = 0) :
    Q < (TileRows.hashPairs φ xs).length ∧ overflow t.mem = true ∧
    a ≤ fuel xs.length n 0 ∧ t.time ≤ s.time + charge p Q P.length xs 0 ∧
    next t.mem = pointer t.mem ∧
    ∀ x, pointer t.mem ≤ x → t.mem x = s.mem x := by
  have flag := d.output.result.flag
  have lt : Q < (TileRows.hashPairs φ xs).length := by split at flag <;> omega
  have res := d.output.result.reject lt
  have zero := res.2.2.2.2
  have bound := d.bound
  have time := d.time
  rw [zero] at time bound
  have stop : next t.mem = pointer t.mem := by simp [next,extent,reject]
  refine ⟨lt,res.2.1,bound,time,stop,?_⟩
  intro x hx
  have high := d.high
  apply d.frame.high
  · rw [d.output.base] at hx
    obtain ⟨_,_,_⟩ := order xs.length n p
    omega
  · right; right
    rwa [← d.output.stop,stop]

end Paid

#print axioms tail_placed
#print axioms paid
#print axioms Paid.physical
#print axioms Paid.uniform_bounds
#print axioms Paid.rejection

end CVPRelease.BucketJoint
