import ExactCVP.ReleaseCorrBatchLoop

/-! # Link initialization, both jumps, and the resident loop -/

namespace CVPRelease.CorrBatch

open LinftySVP.Algorithm (Program State Memory bits space WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment_length)
open RSA.RAM.Lib.Compose (mem_rg)
open CVPBase.Distance.Rows (Layout)
open Spec (Coeff Basis)
open Correction (Ready count)

variable {m n p q k : ℕ} {d : Params m n} {P : Program} {s z : State}
    {xs : List (Coeff n)}

/-- A batch execution includes the placed initialization followed by
the chronological loop trace. The output bound uses only accepted rows. -/
structure Execution (d : Params m n) (P : Program) (p q : ℕ) (xs : List (Coeff n))
    (s z : State) (k : ℕ) : Prop extends
    Segment d P s z k d.steps d.time (d.footprint q ((d.survivors xs).length*n)) where
  code : At P s.pc (program s.pc)
  entry : s.pc = d.entry
  start : d.resident s.mem
  buffers : Buffers d.base p q xs.length n
  length : xs.length = d.N
  args : Args p xs.length q s.mem
  input : Rows s.mem p xs
  pc : z.pc = s.pc+173
  well : WellFormed z
  peak : z.peak ≤ max s.peak (space s.mem) + 2*(z.time-s.time)
  ready : d.resident z.mem
  after : Cursors (p+xs.length*n) 0 (q+(d.survivors xs).length*n)
    (d.survivors xs).length z.mem
  output : Rows z.mem q (d.survivors xs)
  parts : ∃ i u j, k = i+j ∧ Placed d P s u i 5 initText initSet ∧
    LoopRun d P p q 0 xs u z j

theorem first_instruction (code : At P s.pc (program s.pc)) :
    P[s.pc]? = some (.const 103 1) := by
  have h := code.left 0 (by rw [fragment_length, init_size]; decide)
  exact h

theorem initialized {u v : Memory} (r : d.resident u)
    (buf : Buffers d.base p q xs.length n) (len : xs.length = d.N)
    (input : Rows u p xs) (hx : ∀ x ∈ xs, ∀ i, bits (x i) ≤ d.v)
    (cur : Cursors p xs.length q 0 v) (fr : SameOutside initSet u v) :
    Pending d p q 0 xs v := by
  have high := r.high
  have lo := buf.input
  refine ⟨r.keep (fun i _ _ => fr i ?_) (fun i _ => fr i ?_), cur,
    by omega, buf, input.keep (fun i _ _ => fr i ?_), hx⟩ <;>
    rw [initSet, mem_rg] <;> omega

/-- The input width may be replaced by any common upper bound on move
and root coordinates. Arbitrary incoming clocks and scratch are allowed. -/
theorem run_with_bounds (code : At P s.pc (program s.pc)) (entry : s.pc = d.entry)
    (live : s.halted = false) (r : d.resident s.mem)
    (args : Args p xs.length q s.mem) (buf : Buffers d.base p q xs.length n)
    (input : Rows s.mem p xs) (len : xs.length = d.N)
    (hx : ∀ x ∈ xs, ∀ i, bits (x i) ≤ d.v) (hu : ∀ y ∈ d.us, ∀ i, bits (y i) ≤ d.v) :
    ∃ k z, Execution d P p q xs s z k := by
  have room := r.high
  have low := r.lower
  have hi := d.window_end
  have pin := buf.inputEnd
  have pout := buf.outputEnd
  have init := init_runs (W := d.window) args (by omega) (by omega) (by omega)
    (d.window_rows len.le)
  obtain ⟨i, u, path, cur⟩ := place_text (d := d) live code.left
    (by rw [entry, init_size]; unfold Params.limit; omega) init (by omega)
  have inv := initialized r buf len input hx cur path.frame
  have atLoop := code.right
  rw [fragment_length, init_size, entry] at atLoop
  have pc : u.pc = d.entry+5 := by rw [path.pc, init_size, entry]
  obtain ⟨j, z, tail⟩ := run_loop atLoop pc path.live inv hu
  have chain := (path.toSegment.enlarge (d.init_subset q ((d.survivors xs).length*n))).join
    tail.toSegment
  have total : Segment d P s z (i+j) d.steps d.time
      (d.footprint q ((d.survivors xs).length*n)) := by
    unfold Params.steps Params.time
    rw [← len]
    exact chain
  have pos : 0 < i+j := by
    by_contra! le
    have law := total.law
    rw [show i+j = 0 by omega] at law
    have eq : s = z := Correction.pure_eq law
    have endPC := tail.pc
    rw [← eq, entry] at endPC
    unfold Params.limit at endPC
    omega
  obtain ⟨well, peak⟩ := Correction.peak_of_first total.law pos live (first_instruction code)
    (by simp) (by simp)
  exact ⟨_, z, total, code, entry, r, buf, len, args, input,
    by rw [tail.pc, entry], well, peak, tail.ready,
    by simpa only [Nat.zero_add] using tail.after, tail.output,
    i, u, j, rfl, path, tail⟩

/-- Public size choices, without an auxiliary width witness or a bound
on the initial current point. -/
def params (B : Basis m n) (t : Fin m → ℚ) (us : List (Coeff n)) (l : Layout)
    (base cp up cap : ℕ) (xs : List (Coeff n)) (entry : ℕ) : Params m n :=
  ⟨B, t, us, l, base, cp, up, cap, xs.length, inputWidth xs us, entry⟩

variable {B : Basis m n} {t : Fin m → ℚ} {us : List (Coeff n)} {c : Coeff n}
    {l : Layout} {base cp up cap : ℕ}

/-- Execute the linked batch at any live placement in an arbitrary host.
Only three argument registers, the resident image and the source are read
on entry. In particular there is no entry condition on the output. -/
theorem run_batch (code : At P s.pc (program s.pc)) (live : s.halted = false)
    (ready : Ready B t c us l base cp up s.mem) (high : 258 ≤ base)
    (room : base+count us+9 < l.coeff) (fuel : s.mem 28 = ↑cap)
    (args : Args p xs.length q s.mem) (buf : Buffers base p q xs.length n)
    (input : Rows s.mem p xs) :
    ∃ k z, Execution (params B t us l base cp up cap xs s.pc) P p q xs s z k :=
  run_with_bounds code rfl live ⟨high, room, fuel, c, ready⟩ args buf input rfl
    (fun _ h => root_bits h us) (fun _ h => move_bits xs h)

end CVPRelease.CorrBatch
#print axioms CVPRelease.CorrBatch.run_with_bounds
#print axioms CVPRelease.CorrBatch.run_batch
