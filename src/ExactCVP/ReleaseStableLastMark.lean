import ExactCVP.ReleaseStableLastFill

/-!
# From representative IDs to their characteristic array

The scatter counts down in register 22. On entry to round k+1 the flags
describe exactly the suffix starting at k+1. The indirect store for the
record at k extends this suffix by one, even when its ID was already marked.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.StableLast

variable {w : Window} {u ids out k : ℕ} {m s : Memory}
variable {xs ys : List (Fin u)} {i : Fin u}

/-- The three descriptor words used throughout the post-pass. -/
structure Args (m : Memory) (ids out u : ℕ) : Prop where
  work : m 201 = (ids : ℤ)
  rows : m 202 = (u : ℤ)
  dest : m 204 = (out : ℤ)

theorem scan_reg {p j : ℕ} (high : 256 < p) (fr : SameOutside (Distinct.scanWrites p u) m s)
    (lo : 200 ≤ j) (hi : j < 256) : s j = m j :=
  fr j (by rw [Distinct.mem_scanWrites]; omega)

theorem scan_other {p q j : ℕ} (high : 256 < q) (sep : apart p u q u)
    (fr : SameOutside (Distinct.scanWrites p u) m s) (hj : j < u) :
    s (q+j) = m (q+j) := by
  unfold apart at sep
  exact fr _ (by rw [Distinct.mem_scanWrites]; omega)

theorem Args.frame {p : ℕ} (h : Args m ids out u) (high : 256 < p)
    (fr : SameOutside (Distinct.scanWrites p u) m s) : Args s ids out u :=
  ⟨(scan_reg high fr (by decide) (by decide)).trans h.work,
   (scan_reg high fr (by decide) (by decide)).trans h.rows,
   (scan_reg high fr (by decide) (by decide)).trans h.dest⟩

/-- Read the ID from the end of the remaining prefix, then address the
flag by the value read. No dirty register or flag is an operand. -/
def markOps : Ops :=
  [.const r[23] 1, .sub r[22] r[22] r[23],
   .add r[24] r[204] r[22], .load r[24] r[24],
   .add r[28] r[201] r[24], .store r[28] r[23]]

def scatter : Text := .whilePos r[22] (block markOps)

def markWrites (p : ℕ) : Finset ℕ := {22, 23, 24, 28, p}

theorem scatter_clean : coinFree (lowered scatter) = true := rfl

theorem mark_sub (ids : ℕ) (i : Fin u) : markWrites (ids+i.val) ⊆ Distinct.scanWrites ids u := by
  simp [markWrites, Finset.insert_subset_iff, Distinct.mem_scanWrites, i.isLt]

theorem mark_run (buf : Buffers w ids out u) (a : Args m ids out u) (hk : k < u)
    (count : m 22 = ((k+1 : ℕ) : ℤ)) (word : m (out+k) = (i.val : ℤ)) :
    Runs w (block markOps) m 6 (markWrites (ids+i.val))
      (fun v => v 22 = (k : ℤ) ∧ v (ids+i.val) = 1) := by
  have low := buf.work.high
  have high := buf.work.bound
  have lo := buf.dest.high
  have hi := buf.dest.bound
  have optr : ((out : ℤ)+(k : ℤ)).toNat = out+k := by omega
  have iptr : ((ids : ℤ)+(i.val : ℤ)).toNat = ids+i.val := by omega
  have ne (j : ℕ) (hj : j ≤ 256) : out+k ≠ j := by omega
  have diff : 22 ≠ ids+i.val := by omega
  have wi : addressBits ids ≤ (w.env 0).width := address_word (by omega)
  have wo : addressBits out ≤ (w.env 0).width := address_word (by omega)
  have wv : addressBits i.val ≤ (w.env 0).width := address_word (by omega)
  have wk : addressBits k ≤ (w.env 0).width := address_word (by omega)
  have ws : bits ((k : ℤ)+1) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := k+1) (by omega)
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have wr : bits ((out : ℤ)+(k : ℤ)) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := out+k) (by omega)
  have ww : bits ((ids : ℤ)+(i.val : ℤ)) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := ids+i.val) (by omega)
  apply Runs.block
  · simp [markOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, count, a.dest, a.work, optr, iptr,
      ne, word, wi, wo, wv, wk, ws, w1, wr, ww]
    omega
  · simp [markOps, writesIn, Named.Op.lower, Op.writeAddress, Op.eval, Finsupp.update_apply,
      markWrites, count, a.dest, a.work, optr, iptr, ne, word]
  · simp [markOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      count, a.dest, a.work, optr, iptr, ne, word, diff]

theorem Flags.cons (h : Flags ids xs m) (high : 256 < ids)
    (fr : SameOutside (markWrites (ids+i.val)) m s) (set : s (ids+i.val) = 1) :
    Flags ids (i :: xs) s := by
  intro j
  by_cases e : j = i
  · subst j
    simpa using set
  · have ne : j.val ≠ i.val := fun h => e (Fin.ext h)
    have keep := fr (ids+j.val) (by
      simp only [markWrites, Finset.mem_insert, Finset.mem_singleton]
      omega)
    simp [keep, h j, e]

/-- Read-only part of a scatter. The source can be shorter than u. -/
structure Records (ids out : ℕ) (ys : List (Fin u)) (m : Memory) : Prop where
  args : Args m ids out u
  words : Radix.IDs m out ys

theorem Records.frame (h : Records ids out ys m) (buf : Buffers w ids out u)
    (len : ys.length ≤ u) (fr : SameOutside (Distinct.scanWrites ids u) m s) :
    Records ids out ys s :=
  ⟨h.args.frame buf.work.high fr, fun j hj =>
    (scan_other buf.dest.high buf.sep fr (hj.trans_le len)).trans (h.words j hj)⟩

/-- Arbitrary repetitions in the input are allowed. All reads of the
representative list finish before compaction can overwrite the list. -/
theorem scatter_run (buf : Buffers w ids out u) (h : Records ids out ys m)
    (len : ys.length ≤ u) (count : m 22 = (ys.length : ℤ))
    (empty : Flags ids ([] : List (Fin u)) m) :
    Runs w scatter m (9*ys.length+3) (Distinct.scanWrites ids u)
      (fun v => v 22 = 0 ∧ Flags ids ys v) := by
  let I (k : ℕ) (v : Memory) := Records ids out ys v ∧ v 22 = (k : ℤ) ∧ Flags ids (ys.drop k) v
  have ctrl : ctl ∈ Distinct.scanWrites ids u := by
    simp [Distinct.mem_scanWrites, show ctl = 256 from rfl]
  have init : I ys.length m := ⟨h, count, by simpa using empty⟩
  have stable : ∀ j v, I j v → I j (v.update ctl 1) := by
    rintro j v ⟨data, num, flags⟩
    have lo := buf.work.high
    refine ⟨data.frame buf len ((SameOutside.refl _ v).update ctrl 1), ?_, ?_⟩
    · simp [Finsupp.update_apply, show ctl = 256 from rfl, num]
    · intro i
      have ne : ids+i.val ≠ 256 := by omega
      simp [Finsupp.update_apply, show ctl = 256 from rfl, ne, flags i]
  have step : ∀ j v, j < ys.length → I (j+1) v →
      Runs w (block markOps) v 6 (Distinct.scanWrites ids u) (I j) := by
    rintro j v hj ⟨data, num, flags⟩
    have sub := mark_sub ids ys[j]
    refine (mark_run buf data.args (hj.trans_le len) num (data.words j hj)).mono sub le_rfl ?_
    rintro z fr ⟨num', marked⟩
    refine ⟨data.frame buf len (fr.mono sub), num', ?_⟩
    rw [List.drop_eq_getElem_cons hj]
    exact flags.cons buf.work.high fr marked
  rw [Nat.mul_comm 9]
  apply (Runs.countdown (r := r[22]) buf.work.room ctrl (len.trans buf.work.count) init
    (fun _ _ hv => hv.2.1) stable step).result
  intro z _ hz
  simpa using hz.2

/-- From completely arbitrary workspace to a proved characteristic array. -/
def markAll : Text := .seq clear scatter

theorem markAll_clean : coinFree (lowered markAll) = true := coinFree_seq clear_clean scatter_clean

theorem markAll_run (buf : Buffers w ids out u) (a : Args m ids out u)
    (len : ys.length ≤ u) (words : WordsAt m out (Radix.encode ys))
    (count : m 22 = (ys.length : ℤ)) :
    Runs w markAll m (8*u+6+(9*ys.length+3)) (Distinct.scanWrites ids u)
      (fun v => v 22 = 0 ∧ Flags ids ys v) := by
  have data : Records ids out ys m := ⟨a, Radix.ids_iff.mpr words⟩
  apply (clear_run buf.work a.work a.rows).seq_same
  rintro v fr ⟨same, empty⟩
  exact scatter_run buf (data.frame buf len fr) len (same.trans count) empty

end CVPRelease.StableLast
