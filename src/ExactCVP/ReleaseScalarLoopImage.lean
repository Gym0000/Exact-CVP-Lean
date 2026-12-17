import ExactCVP.ReleaseScalarLoopRuns

/-! # Instructions in the fixed scalar image -/

namespace CVPRelease.ScalarLoop

open LinftySVP.Algorithm hiding h
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SamplingABI
open ScalarBounds (ratBits attempts)
open GaussRAM (direct relocate)

theorem writes_card : writes.card = 38 := by decide

noncomputable def image : Program := fragment ctl (lowered text) 0

theorem image_length : image.length = 272 := by
  rw [image, fragment_length, text_size]

theorem image_at (base : ℕ) :
    fragment ctl (lowered text) base = image.map (relocate base) :=
  GaussRAM.fragment_shift base _ 0

def tagRead : Instr → Program → Bool
  | .load 24 21, .sub 24 24 23 :: _ => true
  | _, _ => false

/-- Every indirect access is a tag read followed immediately by decoding.
In particular there is no indirect store, halt or random instruction. -/
def decoded : Program → Bool
  | [] => true
  | i :: tail =>
    (direct i || tagRead i tail) && decoded tail

private theorem decoded_direct {P Q : Program} (a : P.all direct = true)
    (b : decoded Q = true) : decoded (P ++ Q) = true := by
  induction P with
  | nil => exact b
  | cons i t ih =>
    rw [List.all_cons, Bool.and_eq_true] at a
    rw [List.cons_append, decoded, a.1, ih a.2]
    rfl

private theorem decoded_append {P Q : Program} (a : decoded P = true)
    (b : decoded Q = true) : decoded (P ++ Q) = true := by
  induction P with
  | nil => exact b
  | cons i t ih =>
    rw [decoded, Bool.and_eq_true, Bool.or_eq_true_iff] at a
    rw [List.cons_append, decoded, Bool.and_eq_true, Bool.or_eq_true_iff]
    refine ⟨a.1.imp_right ?_, ih a.2⟩
    intro tag
    unfold tagRead at tag
    split at tag
    · rfl
    · contradiction

private theorem split_seq (a b : Text) (p : ℕ) :
    fragment ctl (lowered (.seq a b)) p =
      fragment ctl (lowered a) p ++ fragment ctl (lowered b) (p + (lowered a).size) :=
  fragment_seq ..

theorem image_decoded : decoded image = true := by
  have setup : (fragment ctl (lowered Setup.text) 0).all direct = true := rfl
  have read : decoded (fragment ctl (lowered Roll.rollText) 89) = true := rfl
  unfold image text
  rw [split_seq, split_seq, Setup.text_size]
  apply decoded_direct setup
  apply decoded_direct (by rfl)
  change decoded (fragment ctl (.whilePos 245 (lowered body)) 86) = true
  rw [fragment_whilePos]
  apply decoded_append _ (by rfl)
  apply decoded_direct (by rfl)
  unfold body
  rw [split_seq, split_seq, Roll.rollText_size]
  rw [List.append_assoc]
  exact decoded_append read (decoded_direct (Attempt.direct_image 127) (by rfl))

theorem decoded_fetch {P : Program} {i : Instr} {pc : ℕ}
    (ok : decoded P = true) (fetch : P[pc]? = some i) :
    direct i = true ∨ i = .load 24 21 ∧ P[pc+1]? = some (.sub 24 24 23) := by
  induction P generalizing pc with
  | nil => simp at fetch
  | cons op tail ih =>
    rw [decoded, Bool.and_eq_true] at ok
    cases pc with
    | zero =>
      obtain rfl : op = i := Option.some.inj fetch
      rcases Bool.or_eq_true_iff.mp ok.1 with h | h
      · exact .inl h
      · right
        unfold tagRead at h
        split at h
        · exact ⟨rfl, rfl⟩
        · contradiction
    | succ pc =>
      exact ih ok.2 (pc := pc) fetch

theorem placement_limit {P : Program} {pc : ℕ}
    (code : At P pc (fragment ctl (lowered text) pc)) : pc + 272 ≤ P.length := by
  have last : 271 < (fragment ctl (lowered text) pc).length := by
    rw [fragment_length, text_size]
    decide
  have eq := code 271 last
  rw [List.getElem?_eq_getElem last] at eq
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp eq
  omega

end CVPRelease.ScalarLoop
