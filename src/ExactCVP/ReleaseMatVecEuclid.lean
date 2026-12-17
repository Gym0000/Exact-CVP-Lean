import ExactCVP.ReleaseMatVecRaw

/-!
# Euclidean reduction on two nonnegative registers

At each successive coordinate we divide its magnitude by the current gcd.
The bound below charges the loss of gcd bits only once across the entire
vector. The initial zero gcd has credit equal to the coordinate width.
-/

namespace CVPRelease.MatVec

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge
open scoped Matrix

variable {W : Window} {s u : Memory} {E : Finset ℕ} {t : Text} {r : Fin 256}

theorem stopped (room : ctl < W.hi) (ctrl : ctl ∈ E)
    (off : ¬0 < s r.val) (wide : bits (s r.val) ≤ (W.env 0).width) :
    ExactRun W (.whilePos r t) s (s.update ctl 1) 3 E :=
  ⟨Steps.whileDone off room wide, (SameOutside.refl E s).update ctrl 1, prefixIn_whileDone off ctrl⟩

theorem advance {v : Memory} {k l : ℕ} (room : ctl < W.hi) (ctrl : ctl ∈ E)
    (on : 0 < s r.val) (wide : bits (s r.val) ≤ (W.env 0).width)
    (one : ExactRun W t s u k E)
    (tail : ExactRun W (.whilePos r t) (u.update ctl 1) v l E) :
    ExactRun W (.whilePos r t) s v (1+k+2+l) E :=
  ⟨Steps.whileMore on room wide one.steps tail.steps, (one.frame.update ctrl 1).trans tail.frame,
    prefixIn_whileMore on ctrl one.steps one.writes tail.writes⟩

/-- The test word is reset by the body. Both control transfers are charged. -/
theorem once {k : ℕ} (room : ctl < W.hi) (ctrl : ctl ∈ E)
    (on : 0 < s r.val) (wide : bits (s r.val) ≤ (W.env 0).width)
    (one : ExactRun W t s u k E) (reset : u r.val = 0) :
    ExactRun W (.whilePos r t) s (u.update ctl 1) (1+k+2+3) E := by
  have zero : u.update ctl 1 r.val = 0 := by
    have ne : r.val ≠ ctl := Nat.ne_of_lt r.isLt
    simp [Finsupp.update_apply, ne, reset]
  have done : ExactRun W (.whilePos r t) (u.update ctl 1) (u.update ctl 1) 3 E := by
    simpa using stopped (t := t) (s := u.update ctl 1) (r := r) room ctrl
      (by rw [zero]; omega) (by rw [zero]; exact Nat.zero_le _)
  exact advance room ctrl on wide one done

/-- The initial dividend is in 25 and divisor in 22. -/
def modOps : Ops :=
  [.emod ⟨26, by decide⟩ ⟨25, by decide⟩ ⟨22, by decide⟩,
   .mul ⟨25, by decide⟩ ⟨22, by decide⟩ ⟨20, by decide⟩,
   .mul ⟨22, by decide⟩ ⟨26, by decide⟩ ⟨20, by decide⟩]

def euclid : Text := .whilePos ⟨22, by decide⟩ (block modOps)
def gcdWrites : Finset ℕ := {22, 25, 26, 256}

/-- An extra unit pays for a remainder of the same bit length. -/
def rank (x y : ℕ) : ℕ :=
  if y = 0 then 2*x.size else 2*y.size + if (x%y).size = y.size then 2 else 1

theorem mod_shrinks {y z : ℕ} (hz : 0 < z) (lt : z < y) :
    (y%z).size < y.size := by
  have half : 2*(y%z) < y := by
    by_cases h : 2*z ≤ y
    · have := Nat.mod_lt y hz
      omega
    · rw [Nat.mod_eq_sub_mod lt.le, Nat.mod_eq_of_lt (show y-z < z by omega)]
      omega
  have pos := Nat.size_pos.mpr (hz.trans lt)
  have eq : 2^y.size = 2 * 2^(y.size-1) := by
    rw [← pow_succ', Nat.sub_add_cancel pos]
  have hy := Nat.lt_size_self y
  rw [eq] at hy
  have : (y%z).size ≤ y.size-1 := Nat.size_le.mpr (by omega)
  omega

theorem rank_drop (x y : ℕ) (hy : 0 < y) : rank y (x%y) < rank x y := by
  unfold rank
  rw [ite_eq_right hy.ne']
  by_cases hz : x%y = 0
  · rw [ite_eq_left hz]
    split <;> omega
  rw [ite_eq_right hz]
  have h := Nat.mod_lt x hy
  have le := Nat.size_le_size h.le
  have shrinks := mod_shrinks (Nat.pos_of_ne_zero hz) h
  split_ifs <;> omega

variable {x y B : ℕ}

structure Pair (s : Memory) (x y : ℕ) : Prop where
  one : s 20 = 1
  dividend : s 25 = (x : ℤ)
  divisor : s 22 = (y : ℤ)

theorem mod_exact (room : 256 < W.hi) (h : Pair s x y)
    (hx : x.size ≤ (W.env 0).width) (hy : y.size ≤ (W.env 0).width) (pos : 0 < y) :
    ∃ u, ExactRun W (block modOps) s u 3 gcdWrites ∧ Pair (u.update ctl 1) y (x%y) := by
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wx : addressBits x ≤ (W.env 0).width := hx
  have wy : addressBits y ≤ (W.env 0).width := hy
  have rem : bits ((x : ℤ) % y) ≤ (W.env 0).width := by
    rw [← Int.natCast_emod]
    exact (Nat.size_le_size (Nat.mod_lt x pos).le).trans hy
  have safe : safeBlock W modOps s := by
    simp [modOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, h.one, h.dividend, h.divisor, wx, wy, rem, one]
    omega
  have wr : writesIn gcdWrites modOps s := by
    simp [modOps, writesIn, Named.Op.lower, Op.writeAddress, gcdWrites]
  refine ⟨_, ExactRun.ofBlock modOps safe wr, ?_⟩
  constructor <;> simp [modOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
    show ctl = 256 from rfl, h.one, h.dividend, h.divisor, Int.natCast_emod]

theorem euclid_exact (room : 256 < W.hi) (h : Pair s x y)
    (hx : x.size ≤ (W.env 0).width) (hy : y.size ≤ (W.env 0).width) :
    ∃ u k, ExactRun W euclid s u k gcdWrites ∧ u 25 = (↑(Nat.gcd y x) : ℤ) ∧
      k + 12*(Nat.gcd y x).size ≤ 6*rank x y + 3 := by
  have ctrl : ctl ∈ gcdWrites := by decide
  induction y using Nat.strong_induction_on generalizing s x with
  | ind y ih =>
    have wide : bits (s 22) ≤ (W.env 0).width := by rw [h.divisor]; exact hy
    by_cases hz : y = 0
    · subst y
      have off : ¬0 < s 22 := by rw [h.divisor]; simp
      refine ⟨_, _, stopped (r := 22) (t := block modOps) room ctrl off wide, ?_, ?_⟩
      · simp [Finsupp.update_apply, show ctl = 256 from rfl, h.dividend]
      · simp [rank]
        omega
    have pos := Nat.pos_of_ne_zero hz
    have on : 0 < s 22 := by rw [h.divisor]; omega
    obtain ⟨v, body, next⟩ := mod_exact room h hx hy pos
    have lt := Nat.mod_lt x pos
    obtain ⟨u, k, tail, gcd, cost⟩ := ih _ lt next hy ((Nat.size_le_size lt.le).trans hy)
    rw [Nat.gcd_rec y x]
    refine ⟨u, _, advance (r := 22) room ctrl on wide body tail, gcd, ?_⟩
    have := rank_drop x y pos
    omega

def credit (B g : ℕ) := if g = 0 then B else g.size

theorem euclid_cost {k : ℕ} (hx : x.size ≤ B)
    (cost : k + 12*(Nat.gcd y x).size ≤ 6*rank x y + 3) :
    k + 12*credit B (Nat.gcd y x) ≤ 15 + 12*credit B y := by
  by_cases h : y = 0
  · subst y
    simp [rank, credit] at cost ⊢
    split_ifs <;> omega
  have pos := Nat.gcd_pos_of_pos_left x (Nat.pos_of_ne_zero h)
  simp only [credit, ite_eq_right h, ite_eq_right pos.ne']
  simp only [rank, ite_eq_right h] at cost
  split at cost <;> omega

#print axioms euclid
#print axioms euclid_exact
#print axioms euclid_cost

end CVPRelease.MatVec
