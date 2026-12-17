import ExactCVP.ReleaseRollStep

/-!
# Exact execution on one resident block

The first reader supplies the address of the second word. Its output is
saved across the second reader using the latter's smaller write set. The
entire execution also has a single write certificate for arbitrary placement.
-/

namespace CVPRelease.Roll
open LinftySVP.Algorithm hiding h
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SamplingABI

variable {w : Window} {src s t : ℕ} {m u v : Memory} {a d : Text} {j k : ℕ}
  {x : Scalar.Tape s} {y : Scalar.Tape t}

/-- Package an exact path and the two frame certificates for this reader. -/
structure Path (w : Window) (a : Text) (m u : Memory) (j : ℕ) : Prop where
  steps : Steps w a m u j
  frame : SameOutside writes m u
  stores : PrefixIn a m j writes

theorem Path.seq (f : Path w a m u j) (g : Path w d u v k) :
    Path w (.seq a d) m v (j + k) :=
  ⟨f.steps.seq g.steps, f.frame.trans g.frame, by
    simpa only [Finset.union_self] using prefixIn_seq f.steps f.stores g.stores⟩

theorem Path.ofBlock {ops : Ops} (safe : safeBlock w ops m) (wr : writesIn writes ops m) :
    Path w (block ops) m (evalBlock ops m) ops.length :=
  ⟨Steps.block _ safe, evalBlock_frame wr, prefixIn_block _ safe wr⟩

theorem read_exact (bound : Draw.Bounds w src s) (input : Draw.InputAt m src (List.ofFn x)) :
    ∃ u, Path w Draw.packText m u (Draw.ticks s) ∧ Draw.OutputAt u src (List.ofFn x) ∧
      u 240 = m 240 := by
  have h : Draw.Bounds w src (List.ofFn x).length := by rwa [List.length_ofFn]
  obtain ⟨u, steps, out, fr, pre⟩ := Draw.pack_exact h input
  rw [List.length_ofFn] at steps pre
  exact ⟨u, ⟨steps, fr.mono draw_subset, prefixIn_mono pre draw_subset⟩, out, fr 240 (by decide)⟩

/-- The register interface also works at zero width on either side. No bound
on the combined numeric value of the two words is required. -/
theorem pair_exact (bound : Bounds w src s t) (base : m 225 = (src : ℤ))
    (len₁ : m 233 = (s : ℤ)) (len₂ : m 234 = (t : ℤ))
    (left : Pilot.B.Tagged m src (List.ofFn x))
    (right : Pilot.B.Tagged m (src + s) (List.ofFn y)) :
    ∃ u, Path w rollText m u (ticks (s + t)) ∧
      Words u (Pilot.B.pack (List.ofFn x)) (Pilot.B.pack (List.ofFn y)) ∧
      u 225 = ((src + (s + t) : ℕ) : ℤ) := by
  have prep := Path.ofBlock (prepare_safe bound base len₁) (prepare_writes m)
  obtain ⟨v, first, out, _⟩ :=
    read_exact bound.first (prepare_input bound base len₁ left)
  have head := prep.seq first
  have len : v 234 = (t : ℤ) := (head.frame 234 (by decide)).trans len₂
  have high := bound.high
  have rest := tags_of_frame head.frame (by omega : 257 < src + s) right
  have mid := Path.ofBlock (advance_safe bound out len) (advance_writes v)
  obtain ⟨idx, args⟩ := advance_input bound out len rest
  obtain ⟨z, second, result, keep⟩ := read_exact bound.second args
  have last := Path.ofBlock (finish_safe bound result) (finish_writes z)
  rw [ticks_eq]
  exact ⟨_, ((head.seq mid).seq second).seq last, finish_output (keep.trans idx) result⟩

/-- Splitting the *same* tagged region uses exactly the offsets of
`Scalar.front` and `Scalar.back`. -/
theorem tagged_split {z : Scalar.Tape (s + t)}
    (data : Pilot.B.Tagged m src (List.ofFn z)) :
    Pilot.B.Tagged m src (List.ofFn (Scalar.front s t z)) ∧
      Pilot.B.Tagged m (src + s) (List.ofFn (Scalar.back s t z)) := by
  have cells := Draw.tagged_ofFn_iff.mp data
  refine ⟨Draw.tagged_ofFn_iff.mpr fun i => cells (i.castAdd t),
    Draw.tagged_ofFn_iff.mpr fun i => ?_⟩
  rw [Nat.add_assoc]
  exact cells (i.natAdd s)

/-- Identification of the physical big-endian fold with the bounded word. -/
theorem word_val (x : Scalar.Tape s) : (Scalar.word x).val = Pilot.B.pack (List.ofFn x) := by
  rw [Scalar.word_eq_ticket]
  rfl

theorem unpack_exact {z : Scalar.Tape (s + t)} (bound : Bounds w src s t)
    (base : m 225 = (src : ℤ)) (len₁ : m 233 = (s : ℤ)) (len₂ : m 234 = (t : ℤ))
    (data : Pilot.B.Tagged m src (List.ofFn z)) :
    ∃ u, Path w rollText m u (ticks (s + t)) ∧
      Words u (Scalar.unpack s t z).1.val (Scalar.unpack s t z).2.val ∧
      u 225 = ((src + (s + t) : ℕ) : ℤ) := by
  obtain ⟨left, right⟩ := tagged_split data
  simpa only [Scalar.unpack, word_val] using pair_exact bound base len₁ len₂ left right

/-- All observable ABI results for one call. The original memory is retained
in the statement to express preservation even for unspecified ABI fields. -/
structure OutputAt (m u : Memory) (q c : ℚ) (p src : ℕ)
    (z : Scalar.Tape (blockSize q c p)) : Prop where
  header : Header u q c p
  kept : Preserved m u
  data : Pilot.B.Tagged u src (List.ofFn z)
  cursor : u 225 = ((src + blockSize q c p : ℕ) : ℤ)
  words : Words u (Scalar.unpack (indexSize q c p) (h p) z).1.val
    (Scalar.unpack (indexSize q c p) (h p) z).2.val

variable {q c : ℚ} {p : ℕ} {z : Scalar.Tape (blockSize q c p)}

/-- Exact instruction count, actual write prefixes, and all results on the
given block, with no sign, distribution or workspace hypothesis. -/
theorem roll_exact (bound : Bounds w src (indexSize q c p) (h p)) (hdr : Header m q c p)
    (base : m 225 = (src : ℤ)) (data : Pilot.B.Tagged m src (List.ofFn z)) :
    ∃ u, Steps w rollText m u (ticks (blockSize q c p)) ∧ OutputAt m u q c p src z ∧
      SameOutside writes m u ∧ PrefixIn rollText m (ticks (blockSize q c p)) writes := by
  obtain ⟨u, path, words, cursor⟩ := unpack_exact bound base hdr.indexBits hdr.coinBits data
  exact ⟨u, path.steps, ⟨header_of_frame path.frame hdr, preserved_of_frame path.frame,
    tags_of_frame path.frame bound.high data, cursor, words⟩, path.frame, path.stores⟩

/-- Library entry point for an arbitrary caller window. -/
theorem roll_runs (bound : Bounds w src (indexSize q c p) (h p)) (hdr : Header m q c p)
    (base : m 225 = (src : ℤ)) (data : Pilot.B.Tagged m src (List.ofFn z)) :
    Runs w rollText m (ticks (blockSize q c p)) writes (fun u => OutputAt m u q c p src z) := by
  obtain ⟨u, steps, out, fr, pre⟩ := roll_exact bound hdr base data
  exact ⟨u, _, steps, le_rfl, out, fr, pre⟩

end CVPRelease.Roll
