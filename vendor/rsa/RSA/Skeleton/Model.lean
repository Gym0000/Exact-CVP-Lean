module

public import RSA.Spec.Main
public import LinftySVP.Layered.Model
import LinftySVP.Preprocessing.NatEncoding
import RSA.SpecFacts.Encoding
import RSA.Verify.PrivateExponent

/-! Counted value models for the public input and the supplied output triple.
Each binary digit and each field terminator takes one model iteration. -/

public section

namespace RSA.Skeleton

open FasterSVP.GDD26 (encNat)
open LinftySVP.Layered (Comp)

structure Counted (α : Type*) where
  value : α
  ops : ℕ
  deriving Repr

@[expose] def Counted.bind {α β} (r : Counted α) (f : α → Counted β) : Counted β :=
  let s := f r.value
  ⟨s.value, r.ops + s.ops⟩

/-- The existing refinement framework observes the same value and operation count. -/
@[expose] noncomputable def Counted.toComp {α} (r : Counted α) : Comp α :=
  Comp.pay r.ops (Comp.pure r.value)

theorem Counted.toComp_dist {α} (r : Counted α) :
    r.toComp.dist = PMF.pure (r.value, r.ops) := Comp.dist_pay_pure ..

theorem Counted.toComp_bind {α β} (r : Counted α) (f : α → Counted β) :
    (r.bind f).toComp = r.toComp.bind (fun a => (f a).toComp) := by
  simp [Counted.toComp, Counted.bind]

/-- Reject an unterminated field and redundant most-significant zero digits.
The suffix is shared with the next invocation. -/
@[expose] def readNat : List Bool → Counted (Option (ℕ × List Bool))
  | [] | [true] => ⟨none, 1⟩
  | false :: rest => ⟨some (0, rest), 1⟩
  | true :: b :: rest =>
    let hi := readNat rest
    let v := hi.value.bind fun (u, tail) =>
      if !b && u == 0 then none else some (2 * u + b.toNat, tail)
    ⟨v, hi.ops + 1⟩

@[expose] def parseInput (xs : List Bool) : Counted (Option (ℕ × ℕ)) :=
  (readNat xs).bind fun
    | none => ⟨none, 1⟩
    | some (n, rest) => (readNat rest).bind fun
      | some (e, []) => ⟨some (n, e), 1⟩
      | _ => ⟨none, 1⟩

private theorem field_cons (n : ℕ) (pos : 0 < n) :
    encNat n = true :: decide (n % 2 = 1) :: encNat (n / 2) := by
  unfold encNat
  rw [LinftySVP.Preprocessing.NatEncoding.bits_cons n pos]
  rfl

private theorem size_half (n : ℕ) (pos : 0 < n) : n.size = (n/2).size + 1 := by
  have h := congrArg List.length (LinftySVP.Preprocessing.NatEncoding.bits_cons n pos)
  simpa only [List.length_cons, Nat.size_eq_bits_len] using h

theorem readNat_encode (n : ℕ) (tail : List Bool) :
    readNat (encNat n ++ tail) = ⟨some (n, tail), n.size + 1⟩ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n = 0
    · subst n; rfl
    · have hn := Nat.pos_of_ne_zero hz
      have ht := ih (n/2) (Nat.div_lt_self hn (by decide))
      rw [field_cons n hn]
      simp only [List.cons_append, readNat, ht, Option.bind_some, size_half n hn]
      by_cases b : n % 2 = 1
      · simp [b, show 2*(n/2)+1 = n by omega]
      · simp [b, show n/2 ≠ 0 by omega, show 2*(n/2) = n by omega]

/-- A successful scan pins down the actual bit prefix, including minimality. -/
theorem readNat_sound (xs : List Bool) {n : ℕ} {tail : List Bool}
    (h : (readNat xs).value = some (n, tail)) : xs = encNat n ++ tail := by
  match xs with
  | [] | [true] => simp [readNat] at h
  | false :: rest =>
    simp [readNat] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | true :: b :: rest =>
    cases hh : (readNat rest).value with
    | none => simp [readNat, hh] at h
    | some pair =>
      obtain ⟨u, suffix⟩ := pair
      have hs := readNat_sound rest hh
      cases b
      · by_cases hu : u = 0
        · simp [readNat, hh, hu] at h
        · simp [readNat, hh, hu] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [field_cons (2*u) (by omega), hs]
          simp
      · simp [readNat, hh] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [field_cons (2*u+1) (by omega), hs]
        simp [show (2*u+1)/2 = u by omega]

theorem parseInput_encode (n e : ℕ) :
    parseInput (RSA.Spec.encodeInput n e) = ⟨some (n,e), n.size + e.size + 3⟩ := by
  have lastField := readNat_encode e []
  rw [List.append_nil] at lastField
  simp [parseInput, Counted.bind, RSA.Spec.encodeInput, readNat_encode, lastField]
  omega

theorem parseInput_iff (xs : List Bool) (n e : ℕ) :
    (parseInput xs).value = some (n, e) ↔ xs = RSA.Spec.encodeInput n e := by
  refine ⟨?_, fun h => h ▸ congrArg Counted.value (parseInput_encode n e)⟩
  intro h
  cases ha : (readNat xs).value with
  | none => simp [parseInput, Counted.bind, ha] at h
  | some pair =>
    obtain ⟨a, tail⟩ := pair
    cases hb : (readNat tail).value with
    | none => simp [parseInput, Counted.bind, ha, hb] at h
    | some pair =>
      obtain ⟨b, rest⟩ := pair
      cases rest with
      | cons => simp [parseInput, Counted.bind, ha, hb] at h
      | nil =>
        obtain ⟨rfl, rfl⟩ : a = n ∧ b = e := by simpa [parseInput, Counted.bind, ha, hb] using h
        simpa [RSA.Spec.encodeInput, readNat_sound tail hb] using readNat_sound xs ha

/-- Prepend one field to an already encoded suffix. Each recursive call
consumes a binary digit and each result cell is constructed once. -/
@[expose] def prependNat (n : ℕ) (tail : List Bool) : Counted (List Bool) :=
  if h : n = 0 then ⟨false :: tail, 1⟩ else
    let hi := prependNat (n/2) tail
    ⟨true :: decide (n % 2 = 1) :: hi.value, hi.ops + 1⟩
termination_by n

theorem prependNat_spec (n : ℕ) (tail : List Bool) :
    prependNat n tail = ⟨encNat n ++ tail, n.size + 1⟩ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [prependNat]
    split
    · rename_i hz; subst n; rfl
    · rename_i hz
      have pos := Nat.pos_of_ne_zero hz
      rw [ih (n/2) (Nat.div_lt_self pos (by decide)), field_cons n pos, size_half n pos]
      rfl

@[expose] def writeTriple (p q d : ℕ) : Counted (List Bool) :=
  (prependNat d []).bind fun ds =>
    (prependNat q ds).bind fun qs => prependNat p qs

theorem writeTriple_spec (p q d : ℕ) :
    writeTriple p q d = ⟨RSA.Spec.encodeOutput p q d, p.size + q.size + d.size + 3⟩ := by
  simp [writeTriple, Counted.bind, prependNat_spec, RSA.Spec.encodeOutput, List.append_assoc]
  omega

theorem output_length (p q d : ℕ) :
    (RSA.Spec.encodeOutput p q d).length = 2 * (p.size + q.size + d.size) + 3 := by
  simp [RSA.Spec.encodeOutput, Nat.size_eq_bits_len]
  omega

/-- A uniform capacity can be chosen before either call, using only public input length. -/
theorem public_output_capacity {ε c : ℚ} {p q e : ℕ} (h : RSA.Spec.Valid ε c p q e) :
    (RSA.Spec.encodeOutput p q (RSA.Spec.privExp p q e)).length ≤
      3 * (RSA.Spec.inputSize (p*q) e + 1) := by
  have hp := Nat.size_le_size (Nat.le_mul_of_pos_right p h.2.1.pos)
  have hq := Nat.size_le_size (Nat.le_mul_of_pos_left q h.1.pos)
  have hd := (RSA.Verify.privExp_spec (RSA.Verify.Std.of_valid h)).2.1
  have hφ : RSA.Spec.phi p q ≤ p*q := Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..)
  have hw := Nat.size_le_size (hd.le.trans hφ)
  rw [output_length, RSA.SpecFacts.inputSize_exact]
  omega

end RSA.Skeleton
