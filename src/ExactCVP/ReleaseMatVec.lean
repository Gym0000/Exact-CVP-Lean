import ExactCVP.ReleaseEdge
import ExactCVP.ReleaseNetTape
import ExactCVP.ReleaseMatVecCost
import ExactCVP.ReleaseMatVecCheck

/-!
# Returning signed matrix-vector arithmetic after an external reply

The ABI uses cells 210–216 for m, n, matrix base, vector base, destination
base, multiplier and acceptance bit. Layout uses exclusive ends. No entry
contents are imposed on the destination or working cells. The write frame
consists of cells 20–29, 200, 202, 256 and the m output words.

* `rawText` writes a times D times x. Its length is 31. The exact counts
  are 8 + m*(10*n + 15) for bit one and 8 + 15*m for bit zero.
* `imageText` is the unscaled change of basis. It ignores cell 215.
* `decodeText` adds the coordinate gcd and orientation required by
  `NetTape.Call.decode` before applying the multiplier. Its length is 96.
  `raw_eq_decode_iff` characterizes agreement with the shorter program.
  `Boundary.different` gives a concrete counterexample to unconditional agreement.
* `raw_run`, `image_run`, `decode_run` and `finish_run` use Compose.Runs.
  The placed versions expose the deterministic law, bounds and time,
  and the frame of every prefix. `raw_bit_cost` and `finish_bit_cost` give
  explicit charges independent of unused width in the caller's window.
* `raw_reject_avoids` and `decode_reject_avoids` exclude both source ranges
  from every executed memory address. Neither source needs valid payloads
  or bounded words on rejection.

With w magnitude bits per input, the multiply, accumulator and final scale
need 2*w, 2*w + n.size and 3*w + n.size bits. The decoder uses the image
buffer for both normalization passes. Its extra instruction bound accounts
for Euclidean division with at most 12*(2*w + n.size) width-dependent ticks.
-/

namespace CVPRelease.MatVec

open LinftySVP.Algorithm (bits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge
open scoped Matrix
open GDD.External.SD16
open NetTape (Call Plan)

variable {W : Window} {s : Memory} {p q r m n w L : ℕ} {a : ℤ} {ok : Bool}
  {D : Mat m n} {x : Vec n} {P : Program} {t : State}

/-- The canonical library encoding is row-major, with no tags or lengths
embedded in the integer arrays. -/
theorem raw_words_run (lay : Layout W p q r m n) (args : Args p q r m n a true s)
    (data : WordsAt s p (zm D)) (vec : WordsAt s q (List.ofFn x))
    (hd : FitsTable w D) (hx : Fits w x) (ha : bits a ≤ w) (hw : 3*w ≤ W.width) :
    Runs W rawText s (ticks m n) (writes r m) (fun u =>
      WordsAt u r (List.ofFn (product a D x)) ∧ WordsAt u p (zm D) ∧
      WordsAt u q (List.ofFn x) ∧ Args p q r m n a true u) := by
  have input : Inputs p q w D x s :=
    ⟨tableAt_iff_words.mpr data, rowAt_iff_words.mpr vec, hd, hx⟩
  obtain ⟨u, path, out, _⟩ := raw_exact lay args input ha hw
  obtain ⟨mat, reply⟩ := lay.sources input.data input.vec path.frame
  have desc := (lay.preserved path.frame).1
  refine path.runs ⟨rowAt_iff_words.mp out, tableAt_iff_words.mp mat, rowAt_iff_words.mp reply, ?_⟩
  exact ⟨(desc 210 (by decide) (by decide)).trans args.rows,
    (desc 211 (by decide) (by decide)).trans args.cols,
    (desc 212 (by decide) (by decide)).trans args.matrix,
    (desc 213 (by decide) (by decide)).trans args.vector,
    (desc 214 (by decide) (by decide)).trans args.dest,
    (desc 215 (by decide) (by decide)).trans args.factor,
    (desc 216 (by decide) (by decide)).trans args.flag⟩

/-- Physical caller interface with no logical matrix or reply argument.
The result refers to the entry memory even when the input ranges overlap. -/
theorem raw_from_memory_placed (lay : Layout W p q r m n) (args : Args p q r m n a ok t.mem)
    (payload : ok = true → RegionFits t.mem p (m*n) w ∧ RegionFits t.mem q n w)
    (ha : bits a ≤ w) (hw : 3*w ≤ W.width) (live : t.halted = false)
    (code : At P t.pc (rawProgram t.pc)) (limit : t.pc + 31 ≤ L) :
    ∃ z, Returned W L P t z p q r n 31 (count ok m n) (outWidth w n)
      (answer ok a (Matrix.of (tableView t.mem p m n)) (rowView t.mem q n)) ∧
      z.time ≤ t.time + W.unit L * (15 * (1 + m*(n+1))) ∧
      (ok = false → AvoidsInputs P t (count ok m n) p q m n) := by
  apply raw_placed lay args _ ha hw live code limit
  intro hon
  obtain ⟨mat, vec⟩ := payload hon
  exact ⟨fun _ _ => rfl, fun _ => rfl, mat.rows, fun i => vec _ i.isLt⟩

/-- Accepted square specialization for a call of arbitrary ambient dimension.
Only the saved change of basis, multiplier and returned coefficients matter. -/
theorem decode_placed {c : Call m n} (lay : Layout W p q r n n)
    (args : Args p q r n n c.multiplier true t.mem) (h : Inputs p q w c.change x t.mem)
    (ha : bits c.multiplier ≤ w) (hw : 3*w ≤ W.width)
    (live : t.halted = false) (code : At P t.pc (decodeProgram t.pc)) (limit : t.pc + 96 ≤ L) :
    ∃ z k, Returned W L P t z p q r n 96 k (outWidth w n) (c.decode x) ∧
      k ≤ decodeTicks n w ∧ z.time ≤ t.time + W.unit L * decodeTicks n w :=
  finish_placed (plan := .ask c) (reply := some x) lay ⟨args, h, ha⟩ hw live code limit

/-- Rejection needs no bounds on any signed data, including the multiplier.
The stored vector is unconditionally zero. -/
theorem decode_reject_placed (lay : Layout W p q r n n) (args : Args p q r n n a false t.mem)
    (live : t.halted = false) (code : At P t.pc (decodeProgram t.pc)) (limit : t.pc + 96 ≤ L) :
    ∃ z, Returned W L P t z p q r n 96 (ticks n 0 + 4) 0 (0 : Vec n) ∧
      AvoidsInputs P t (ticks n 0 + 4) p q n n := by
  obtain ⟨_, path, out, _⟩ := decode_reject_exact lay args
  obtain ⟨z, ret⟩ := placed lay path out (width := 0) (fun _ => Nat.zero_le _) live code limit
  exact ⟨z, ret, decode_reject_avoids lay args rfl live code⟩

#print axioms rawText
#print axioms imageText
#print axioms decodeText
#print axioms rawProgram
#print axioms decodeProgram
#print axioms ticks
#print axioms decodeTicks
#print axioms raw_bit_cost
#print axioms finish_bit_cost
#print axioms raw_words_run
#print axioms raw_from_memory_placed
#print axioms raw_eq_decode_iff
#print axioms raw_decode_run
#print axioms image_run
#print axioms raw_run
#print axioms decode_run
#print axioms finish_run
#print axioms decode_placed
#print axioms decode_reject_placed
#print axioms finish_placed

end CVPRelease.MatVec
