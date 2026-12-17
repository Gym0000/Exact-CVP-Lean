import ExactCVP.ReleaseRouteTapeCode

/-! # Reading from the most significant end

Each lemma allows an already accumulated high part. Only the specification
uses powers. The RAM appends a bit by two additions.
-/

namespace CVPRelease.RouteTape

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open TapeRAM (Resident Reads readsIn sources Accesses)
open Front (Bits cut number readDigit readRecord readList recordBits recordBits_eq)
open CVP CVP.IntegerAveraging CVP.PairStream

variable {p k B a N : ℕ} {α : Type}

theorem push_size (a : ℕ) (b : Bool) :
    (2*a + b.toNat).size ≤ a.size + 1 := by
  apply Nat.size_le.mpr
  rw [pow_succ]
  have := Nat.lt_size_self a
  have := b.toNat_le
  omega

theorem number_first (t : Bits (p+1)) :
    (number (p+1) t).val =
      (t 0).toNat + 2 * (number p (fun i => t i.succ)).val := by
  have h (b : Bool) : (Front.bit b).val = b.toNat := by cases b <;> rfl
  exact congrArg (· + 2 * (number p (fun i => t i.succ)).val) (h (t 0))

/-- Peel off the last physical bit of a little-endian integer. -/
theorem number_last (t : Bits (p+1)) :
    (number (p+1) t).val = (number p (fun i => t i.castSucc)).val +
      2^p * (t (Fin.last p)).toNat := by
  induction p with
  | zero =>
    rw [number_first, pow_zero, one_mul]
    change (t 0).toNat + 2*0 = 0 + (t 0).toNat
    omega
  | succ p ih =>
    rw [number_first, number_first (p := p) (fun i => t i.castSucc),
      ih (fun i => t i.succ), pow_succ]
    change (t 0).toNat + 2 * ((number p (fun i => t i.succ.castSucc)).val +
      2^p * (t (Fin.last (p+1))).toNat) =
      (t 0).toNat + 2 * (number p (fun i => t i.succ.castSucc)).val +
      2^p * 2 * (t (Fin.last (p+1))).toNat
    ring

def groupValue (t : Bits p) (a : ℕ) := (number p t).val + 2^p * a

theorem group_step (t : Bits (p+1)) (a : ℕ) :
    groupValue t a = groupValue (p := p) (fun i => t i.castSucc)
      (2*a + (t (Fin.last p)).toNat) := by
  rw [groupValue, groupValue, number_last, pow_succ]
  ring

theorem group_size (t : Bits p) (a : ℕ) : (groupValue t a).size ≤ a.size + p := by
  induction p generalizing a with
  | zero => simp [groupValue, number]
  | succ p ih =>
    rw [group_step]
    exact (ih _ _).trans (by have := push_size a (t (Fin.last p)); omega)

def digitValue (t : Bits (p+1)) (a : ℕ) :=
  RouteKey.digitWord (readDigit p t) + (2*2^p)*a

theorem digit_step (t : Bits (p+1)) (a : ℕ) :
    digitValue t a =
      2 * groupValue (cut 1 p t).2 a + (t (Fin.last p)).toNat := by
  change 2 * (number p (cut 1 p t).2).val + (t (Fin.last p)).toNat +
    (2*2^p)*a = 2*((number p (cut 1 p t).2).val + 2^p*a) + (t (Fin.last p)).toNat
  ring

theorem digit_size (t : Bits (p+1)) (a : ℕ) :
    (digitValue t a).size ≤ a.size + (p+1) := by
  rw [digit_step]
  exact (push_size _ _).trans (by have := group_size (cut 1 p t).2 a; omega)

theorem code_snoc (ds : List (Digit N)) (d : Digit N) :
    RouteWord.code (ds ++ [d]) =
      RouteWord.code ds + (2*N)^ds.length * RouteKey.digitWord d := by
  induction ds with
  | nil =>
    change RouteKey.digitWord d + 2*N*0 = 0 + (2*N)^0 * RouteKey.digitWord d
    ring
  | cons x xs ih =>
    rw [List.cons_append, RouteWord.code_cons, ih, RouteWord.code_cons,
      List.length_cons, pow_succ]
    ring

theorem inner_length (f : Bits B → α) (t : Bits (recordBits B p k)) :
    (readRecord p f k t).inner.length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [readRecord]
    change ((readRecord p f k (cut (p+1) (recordBits B p k) t).2).inner ++ [_]).length = _
    rw [List.length_append, ih, List.length_singleton]

/-- The accumulator beyond this record occupies the higher digit positions. -/
def recordValue (f : Bits B → α) (t : Bits (recordBits B p k)) (a : ℕ) :=
  RouteWord.route (readRecord p f k t) + (2*2^p)^(k+1)*a

theorem record_base (f : Bits B → α) (t : Bits (recordBits B p 0)) (a : ℕ) :
    recordValue (p := p) (k := 0) f t a = digitValue (cut (p+1) B t).1 a := by
  change RouteKey.digitWord (readDigit p (cut (p+1) B t).1) + 2*2^p*0 +
    (2*2^p)^1*a = _
  rw [Nat.mul_zero, Nat.add_zero, pow_one]
  rfl

theorem record_step (f : Bits B → α) (t : Bits (recordBits B p (k+1))) (a : ℕ) :
    recordValue (p := p) (k := k+1) f t a =
      recordValue (p := p) (k := k) f (cut (p+1) (recordBits B p k) t).2
        (digitValue (cut (p+1) (recordBits B p k) t).1 a) := by
  let s := cut (p+1) (recordBits B p k) t
  let x := readRecord p f k s.2
  let d := readDigit p s.1
  change RouteWord.code ((x.inner ++ [x.rootDigit]) ++ [d]) + (2*2^p)^(k+1+1)*a =
    RouteWord.code (x.inner ++ [x.rootDigit]) + (2*2^p)^(k+1) *
      (RouteKey.digitWord d + 2*2^p*a)
  have len : x.inner.length = k := inner_length f s.2
  rw [code_snoc, List.length_append, len, List.length_singleton, pow_succ _ (k+1),
    show 2 * Nat.pow 2 p = 2 * 2^p from rfl]
  ring

theorem route_size (f : Bits B → α) (t : Bits (recordBits B p k)) :
    (RouteWord.route (readRecord p f k t)).size ≤ (k+1)*(p+1) := by
  apply Nat.size_le.mpr
  refine (RouteWord.small _).trans_le ?_
  rw [List.length_append, inner_length, List.length_singleton, Nat.pow_eq,
    ← pow_succ', ← pow_mul, Nat.mul_comm (p+1)]

#print axioms number_last
#print axioms record_step
#print axioms route_size

end CVPRelease.RouteTape
