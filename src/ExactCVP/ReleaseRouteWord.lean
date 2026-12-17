import ExactCVP.ReleaseKeyRow
import ExactCVP.ReleasePackRows
import ExactCVP.ReleaseFront

/-!
# A single remaining route word per stored occurrence

The least significant bit chooses the current side. Removing just that
bit makes the comparison key. Division by twice the group count consumes
the whole digit, leaving all future groups and sides unchanged.
-/
namespace CVPRelease.RouteWord
open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.PairStream

variable {N d m n j b : ℕ} {α : Type} {xs ys : List (Digit N)}

def code (ds : List (Digit N)) := RouteKey.pack (2*N) (ds.map RouteKey.digitWord)
def route (x : Record N α) := code (x.inner ++ [x.rootDigit])

def label (k : ℕ) := k / 2
def side (k : ℕ) : Bool := decide (k % 2 = 1)
def next (N k : ℕ) := k / (2*N)

theorem digit_lt (a : Digit N) : RouteKey.digitWord a < 2*N := by
  have := a.1.isLt
  have := a.2.toNat_le
  unfold RouteKey.digitWord
  omega

theorem small (xs : List (Digit N)) : code xs < (2*N)^xs.length := by
  have bound : ∀ a ∈ xs.map RouteKey.digitWord, a < 2*N := by
    intro a ha
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    exact digit_lt x
  exact (RouteKey.pack_lt bound).trans_eq (by rw [List.length_map])

theorem code_eq (len : xs.length = ys.length) : code xs = code ys ↔ xs = ys := by
  suffices h : ∀ zs : List (Digit N), ∀ a ∈ zs.map RouteKey.digitWord, a < 2*N by
    rw [code,code,RouteKey.pack_eq_iff (h _) (h _) (by simp only [List.length_map,len])]
    exact ⟨fun h => (List.map_injective_iff.mpr RouteKey.digitWord_injective) h,
      congrArg (List.map RouteKey.digitWord)⟩
  intro zs a ha
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
  exact digit_lt x

theorem code_cons (a : Digit N) (xs : List (Digit N)) :
    code (a::xs) = RouteKey.digitWord a + 2*N*code xs := rfl

theorem consume (a : Digit N) (xs : List (Digit N)) :
    next N (code (a::xs)) = code xs := by
  have hp : 0 < 2*N := Nat.zero_lt_of_lt (digit_lt a)
  rw [next,code_cons,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (digit_lt a),Nat.zero_add]

theorem split (a : Digit N) (xs : List (Digit N)) :
    label (code (a::xs)) = a.1.val + N*code xs ∧ side (code (a::xs)) = a.2 := by
  have := a.2.toNat_le
  rw [code_cons,RouteKey.digitWord,Nat.mul_assoc]
  unfold label side
  constructor
  · omega
  · cases a.2 <;> simp

theorem label_eq (a b : Digit N) (len : xs.length = ys.length) :
    label (code (a::xs)) = label (code (b::ys)) ↔ a.1 = b.1 ∧ xs = ys := by
  rw [(split a xs).1,(split b ys).1]
  constructor
  · intro e
    have same := congrArg (· % N) e
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.1.isLt,
      Nat.mod_eq_of_lt b.1.isLt] at same
    rw [same,Nat.add_left_cancel_iff] at e
    exact ⟨Fin.ext same,(code_eq len).mp (Nat.mul_left_cancel (Nat.zero_lt_of_lt a.1.isLt) e)⟩
  · rintro ⟨eq,rfl⟩
    rw [eq]

theorem bits (x : Record (Front.groups b) α) (hk : x.inner.length ≤ b) :
    (route x).size ≤ (b+1)*(2*(b+1)+1) := by
  apply Nat.size_le.mpr
  refine (small (x.inner ++ [x.rootDigit])).trans_le ?_
  have pow : 2 * Front.groups b = 2^(2*(b+1)+1) := (pow_succ' 2 _).symm
  rw [List.length_append,List.length_singleton,pow,← pow_mul,Nat.mul_comm (2*(b+1)+1)]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.succ_le_succ hk))

/-- The multiplier is common to every record in the level. -/
def merge (w : ℕ) (path : ℕ) (row : Vec n) :=
  PackRows.key w row + Nat.pow 2 ((w+1)*n) * label path

theorem collision {w a b : ℕ} {x y : Vec n} (hx : Edge.Fits w x) (hy : Edge.Fits w y) :
    merge w a x = merge w b y ↔ label a = label b ∧ x = y := by
  rw [merge,merge,Nat.pow_eq]
  constructor
  · intro e
    have h := congrArg (· % 2^((w+1)*n)) e
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (PackRows.key_lt hx),
      Nat.mod_eq_of_lt (PackRows.key_lt hy)] at h
    rw [h,Nat.add_left_cancel_iff] at e
    exact ⟨Nat.mul_left_cancel (Nat.two_pow_pos _) e,(PackRows.key_eq_iff hx hy).mp h⟩
  · rintro ⟨eq,rfl⟩
    rw [eq]

theorem merge_bits {w a l : ℕ} {x : Vec n} (hx : Edge.Fits w x) (ha : a.size ≤ l) :
    (merge w a x).size ≤ (w+1)*n + l := by
  rw [merge,Nat.pow_eq]
  apply Nat.size_le.mpr
  rw [pow_add]
  have hl := (Nat.div_le_self a 2).trans_lt (Nat.size_le.mp ha)
  refine (Nat.add_lt_add_right (PackRows.key_lt hx) _).trans_le ?_
  rw [Nat.add_comm,← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ hl

#print axioms code
#print axioms route
#print axioms merge
end CVPRelease.RouteWord
