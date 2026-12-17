module

public import ExactCVP.ReleaseAVWHighBits

/-!
# One exact minimum trial for a balanced block

Every decision runs the imported signed word RAM on
up to seven concrete padded inputs. The caller starts from zero and
searches four successive targets at each level, using a single multiplier.
The full list of triples on the true path is used only for analysis.
-/

@[expose] public section

namespace CVP.Checks.AVW.Minimum

open EndStatement HighBits

variable {N P h : Nat}

abbrev Coord (n : Nat) := Fin n × Fin n × Fin n

def positions (n : Nat) : List (Coord n) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).flatMap fun j =>
      (List.finRange n).map fun k => (i,j,k)

theorem mem_positions (p : Coord N) : p ∈ positions N := by
  exact List.mem_flatMap.mpr ⟨p.1,List.mem_finRange _,List.mem_flatMap.mpr
    ⟨p.2.1,List.mem_finRange _,List.mem_map.mpr ⟨p.2.2,List.mem_finRange _,rfl⟩⟩⟩

private theorem flat_length {α β : Type} {n : Nat} (xs : List α) (f : α → List β)
    (len : ∀ x, (f x).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, len, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem positions_length (n : Nat) : (positions n).length = n^3 := by
  unfold positions
  rw [flat_length (n := n*n) _ _ (fun _ => by
    rw [flat_length (n := n) _ _ (fun _ => by rw [List.length_map,List.length_finRange]),
      List.length_finRange]), List.length_finRange]
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]

/-- The three encoded edges have nonnegative integer entries. -/
structure Block (n : Nat) where
  ab : Fin n → Fin n → Nat
  bc : Fin n → Fin n → Nat
  ca : Fin n → Fin n → Nat

def Fits (x : Block N) (h : Nat) : Prop :=
  ∀ i j, x.ab i j < 2^h ∧ x.bc i j < 2^h ∧ x.ca i j < 2^h

def value (x : Block N) (l : Nat) (p : Coord N) : Nat :=
  (x.ab p.1 p.2.1 >>> l) + (x.bc p.2.1 p.2.2 >>> l) + (x.ca p.2.2 p.1 >>> l)

/-- Proof-side minima. Never computed by the trial. -/
def minimum (x : Block N) (l : Nat) : Nat :=
  ((positions N).map (value x l)).min?.getD 0

theorem minimum_spec (hN : 0 < N) (x : Block N) (l : Nat) :
    (∃ p, value x l p = minimum x l) ∧ ∀ p, minimum x l ≤ value x l p := by
  let ps := (positions N).map (value x l)
  have mem (p : Coord N) : value x l p ∈ ps :=
    List.mem_map.mpr ⟨p,mem_positions p,rfl⟩
  unfold minimum
  change (∃ p, value x l p = ps.min?.getD 0) ∧ ∀ p, ps.min?.getD 0 ≤ value x l p
  cases he : ps.min? with
  | none =>
    have hm := mem (⟨0,hN⟩,⟨0,hN⟩,⟨0,hN⟩)
    rw [List.min?_eq_none_iff.mp he] at hm
    contradiction
  | some m =>
    obtain ⟨hm,hmin⟩ := List.min?_eq_some_iff.mp he
    obtain ⟨p,_,eq⟩ := List.mem_map.mp hm
    exact ⟨⟨p,eq⟩, fun q => hmin _ (mem q)⟩

private theorem shr_succ (a l : Nat) : a >>> (l+1) = (a >>> l)/2 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_succ]

theorem minimum_top (hN : 0 < N) {x : Block N} (hx : Fits x h) : minimum x h = 0 := by
  obtain ⟨⟨p,he⟩,_⟩ := minimum_spec hN x h
  rw [← he,value, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt (hx _ _).1, Nat.div_eq_of_lt (hx _ _).2.1, Nat.div_eq_of_lt (hx _ _).2.2]

theorem minimum_window (hN : 0 < N) (x : Block N) (l : Nat) :
    2 * minimum x (l+1) ≤ minimum x l ∧ minimum x l < 2 * minimum x (l+1) + 4 := by
  obtain ⟨⟨p,hp⟩,base⟩ := minimum_spec hN x l
  obtain ⟨⟨q,hq⟩,prev⟩ := minimum_spec hN x (l+1)
  have step (p : Coord N) :
      2 * value x (l+1) p ≤ value x l p ∧ value x l p ≤ 2 * value x (l+1) p + 3 := by
    simp only [value,shr_succ]
    omega
  have p₀ := step p
  have q₀ := step q
  have bp := prev p
  have bq := base q
  omega

def firstEdge (x : Block N) (l m : Nat) : Edge N :=
  fun i j => ((x.ab i j >>> l : Nat) : Int) - m

def secondEdge (x : Block N) (l : Nat) : Edge N :=
  fun j k => (x.bc j k >>> l : Nat)

def thirdEdge (x : Block N) (l : Nat) : Edge N :=
  fun k i => (x.ca k i >>> l : Nat)

def queryTriple (x : Block N) (l m : Nat) (p : Coord N) : Triple :=
  (firstEdge x l m p.1 p.2.1, secondEdge x l p.2.1 p.2.2, thirdEdge x l p.2.2 p.1)

theorem zero_iff (x : Block N) (l m : Nat) (i j k : Fin N) :
    total (firstEdge x l m) (secondEdge x l) (thirdEdge x l) i j k = 0 ↔
      value x l (i,j,k) = m := by
  simp only [total, firstEdge, secondEdge, thirdEdge, value]
  omega

/-- This is fixed before the draw and need never be stored. -/
def truePath (x : Block N) (h : Nat) : List Triple :=
  (List.range h).flatMap fun l =>
    (List.range 4).flatMap fun o =>
      (positions N).map (queryTriple x l (2*minimum x (l+1) + o))

theorem truePath_length (x : Block N) (h : Nat) : (truePath x h).length = 4*h*N^3 := by
  unfold truePath
  rw [flat_length (n := 4*N^3) _ _ (fun _ => by
    rw [flat_length (n := N^3) _ _ (fun _ => by rw [List.length_map,positions_length]),
      List.length_range]), List.length_range, ← Nat.mul_assoc, Nat.mul_comm h]

theorem truePath_mem (x : Block N) {l o : Nat} (hl : l < h) (ho : o < 4) (p : Coord N) :
    queryTriple x l (2 * minimum x (l+1) + o) p ∈ truePath x h := by
  exact List.mem_flatMap.mpr ⟨l,List.mem_range.mpr hl,List.mem_flatMap.mpr
    ⟨o,List.mem_range.mpr ho,List.mem_map.mpr ⟨p,mem_positions p,rfl⟩⟩⟩

theorem truePath_small (hN : 0 < N) {x : Block N} (hx : Fits x h) :
    ∀ q ∈ truePath x h, (difference q).natAbs < 2^(h+3) := by
  intro q hq
  obtain ⟨l,_,hrow⟩ := List.mem_flatMap.mp hq
  obtain ⟨o,ho,hpoints⟩ := List.mem_flatMap.mp hrow
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hpoints
  have bound (a : Nat) (ha : a < 2^h) : a >>> l < 2^h := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) ha
  have prev := (minimum_spec hN x (l+1)).2 p
  simp only [value,shr_succ] at prev
  exact difference_lt (bound _ (hx _ _).1) (bound _ (hx _ _).2.1)
    (bound _ (hx _ _).2.2) (List.mem_range.mp ho) prev

/-! ## The adaptive trial -/

/-- Test increasing targets. A failed test sequence aborts the trial. -/
def firstFour (ask : Nat → Bool) (m : Nat) : Option Nat :=
  if ask (2*m) then some (2*m) else
  if ask (2*m+1) then some (2*m+1) else
  if ask (2*m+2) then some (2*m+2) else
  if ask (2*m+3) then some (2*m+3) else none

/-- Walk from high bits to low bits. Only the most recent value is retained. -/
def walk (ask : Nat → Nat → Bool) : Nat → Nat → Option Nat
  | 0, m => some m
  | l+1, m => (firstFour (ask l) m).bind (walk ask l)

def trial (ask : Nat → Nat → Bool) (h : Nat) : Option Nat := walk ask h 0

/-- The hypothesis is restricted to the *four* queries indexed by the
correct previous minimum. No statement about a wrong path is required. -/
def OnPath (x : Block N) (h : Nat) (ask : Nat → Nat → Bool) : Prop :=
  ∀ l, l < h → ∀ o, o < 4 →
    let m := 2 * minimum x (l+1) + o
    (ask l m = true ↔ ∃ p, value x l p = m)

theorem firstFour_correct (hN : 0 < N) {x : Block N} {ask : Nat → Nat → Bool}
    (ok : OnPath x h ask) {l : Nat} (hl : l < h) :
    firstFour (ask l) (minimum x (l+1)) = some (minimum x l) := by
  let m := minimum x (l+1)
  have win := minimum_window hN x l
  obtain ⟨⟨p,hp⟩,least⟩ := minimum_spec hN x l
  have good (o : Nat) (ho : o < 4) : ask l (2*m + o) = true ↔ ∃ p, value x l p = 2*m + o :=
    ok l hl o ho
  have yes (o : Nat) (ho : o < 4) (he : minimum x l = 2*m + o) : ask l (2*m + o) = true :=
    (good o ho).mpr ⟨p,hp.trans he⟩
  have no (o : Nat) (ho : o < 4) (he : 2*m + o < minimum x l) : ask l (2*m + o) = false := by
    cases ha : ask l (2*m + o) with
    | false => rfl
    | true =>
      obtain ⟨q,hq⟩ := (good o ho).mp ha
      have := least q
      omega
  change firstFour (ask l) m = _
  have cases : minimum x l = 2*m ∨ minimum x l = 2*m+1 ∨ minimum x l = 2*m+2 ∨
      minimum x l = 2*m+3 := by unfold m; omega
  rcases cases with e|e|e|e
  · simp only [firstFour, show ask l (2*m) = true from yes 0 (by decide) e, ↓reduceIte, e]
  · simp only [firstFour,show ask l (2*m) = false from no 0 (by decide) (by omega),
      yes 1 (by decide) e, Bool.false_eq_true, ↓reduceIte,e]
  · simp only [firstFour,show ask l (2*m) = false from no 0 (by decide) (by omega),
      no 1 (by decide) (by omega), yes 2 (by decide) e, Bool.false_eq_true, ↓reduceIte,e]
  · simp only [firstFour,show ask l (2*m) = false from no 0 (by decide) (by omega),
      no 1 (by decide) (by omega), no 2 (by decide) (by omega), yes 3 (by decide) e,
      Bool.false_eq_true, ↓reduceIte,e]

theorem trial_correct (hN : 0 < N) {x : Block N} (hx : Fits x h)
    {ask : Nat → Nat → Bool} (ok : OnPath x h ask) :
    trial ask h = some (minimum x 0) := by
  have loop (l : Nat) (hl : l ≤ h) : walk ask l (minimum x l) = some (minimum x 0) := by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [walk, firstFour_correct hN ok (show l < h by omega)]
      exact ih (by omega)
  have run := loop h (Nat.le_refl _)
  rw [minimum_top hN hx] at run
  exact run

/-- One actual word-RAM trial of a padded instance. A timeout is never
counted as an acceptance. The imported contract supplies termination. -/
def wordYes (code : List Instr) (W fuel : Nat) (x : ExactTriangle.Instance P) : Bool :=
  match exec code fuel 0 (loadWords W ((P : Int) :: ExactTriangle.input x)) with
  | some (v,_) => v
  | none => false

theorem wordYes_iff (code : List Instr) (W fuel : Nat) (x : ExactTriangle.Instance P) :
    wordYes code W fuel x = true ↔ accepts x code W fuel := by
  unfold wordYes accepts
  cases exec code fuel 0 (loadWords W ((P : Int) :: ExactTriangle.input x)) with
  | none => simp
  | some vm => cases vm; simp

def input (hN : 0 < N) (x : Block N) (P D r l m : Nat) (rhs : Int) : ExactTriangle.Instance P :=
  let f := hashEdges (N := N) P D r
  instanceOf P hN (f (firstEdge x l m)) (f (secondEdge x l)) (f (thirdEdge x l)) rhs

def askWord (hN : 0 < N) (x : Block N) (P D r : Nat) (code : List Instr)
    (W fuel l m : Nat) : Bool :=
  (targets (blocks P)).any fun rhs =>
    wordYes code W fuel (input hN x P D r l m rhs)

theorem askWord_iff (hN : 0 < N) (x : Block N) (P D r : Nat) (code : List Instr)
    (W fuel l m : Nat) :
    askWord hN x P D r code W fuel l m = true ↔
    ∃ rhs ∈ targets (blocks P), accepts (input hN x P D r l m rhs) code W fuel := by
  simp only [askWord, List.any_eq_true, wordYes_iff]

/-- Includes all seven word-RAM runs for each of the four targets, even
if a short-circuiting trial will skip some of them. -/
def SolvedOnPath (hN : 0 < N) (x : Block N) (h P D r : Nat)
    (code : List Instr) (W fuel : Nat) : Prop :=
  ∀ l, l < h → ∀ o, o < 4 → ∀ rhs ∈ targets (blocks P),
    ExactTriangle.SolvedBy (input hN x P D r l (2*minimum x (l+1)+o) rhs) code W fuel

/-- The conditional AVW witness is shared over all sizes and all trials.
Every multiplier outside the one fixed bad set recovers the true minimum. -/
theorem block_minimum (h19 : EndStatement.Theorem_19) :
    ∃ (code : List Instr) (b : Nat) (T : Nat → Nat), BigO T (3 - ε_T) ∧
    ∀ (N P h : Nat) (hN : 0 < N), N ≤ P → 2 ≤ P → h ≤ P → (∃ j, P = 2^j) →
    ∀ x : Block N, Fits x h →
    let H := P^10
    let D := 2^(h+3)
    let failures := bad H D (truePath x h)
    16 * failures.length ≤ 5 * (H * D) ∧
    ∀ r : Nat, r < H*D → r ∉ failures →
    ∀ W : Nat, b * (Nat.log2 P + 1) ≤ W →
      SolvedOnPath hN x h P D r code W (T P) ∧
      trial (askWord hN x P D r code W (T P)) h = some (minimum x 0) := by
  obtain ⟨code,b,T,hT,run⟩ := block_queries h19
  refine ⟨code,b,T,hT,?_⟩
  intro N P h hN fit hp hle power x hx H D failures
  obtain ⟨count,tests⟩ := run N P h hN fit hp hle power (truePath x h)
    (Nat.le_of_eq (truePath_length x h)) (truePath_small hN hx)
  refine ⟨count,?_⟩
  intro r hr good W hw
  have both (l : Nat) (hl : l < h) (o : Nat) (ho : o < 4) :=
    tests r hr good (firstEdge x l (2*minimum x (l+1)+o)) (secondEdge x l) (thirdEdge x l)
      (fun i j k => truePath_mem x hl ho (i,j,k)) W hw
  refine ⟨fun l hl o ho => (both l hl o ho).1,trial_correct hN hx ?_⟩
  intro l hl o ho m
  rw [askWord_iff]
  refine (both l hl o ho).2.trans ?_
  constructor
  · rintro ⟨i,j,k,eq⟩
    exact ⟨(i,j,k),(zero_iff x l m i j k).mp eq⟩
  · rintro ⟨⟨i,j,k⟩,eq⟩
    exact ⟨i,j,k,(zero_iff x l m i j k).mpr eq⟩

/-! ## Signed weights and low-digit recovery -/

def entries {α : Type} (e : Fin N → Fin N → α) : List α :=
  (List.finRange N).flatMap fun i => (List.finRange N).map (e i)

theorem entries_mem {α : Type} (e : Fin N → Fin N → α) (i j : Fin N) : e i j ∈ entries e :=
  List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩

def edgeMin (e : Edge N) : Int := (entries e).min?.getD 0

theorem edgeMin_le (e : Edge N) (i j : Fin N) : edgeMin e ≤ e i j := by
  have mem := entries_mem e i j
  unfold edgeMin
  cases h : (entries e).min? with
  | none =>
    rw [List.min?_eq_none_iff.mp h] at mem
    contradiction
  | some m => exact (List.min?_eq_some_iff.mp h).2 _ mem

/-- Translate each edge family by its own minimum, then put one base-N
digit of the witness on each edge. The third family is still CA. -/
def encode (A B C : Edge N) : Block N :=
  let a := edgeMin A
  let b := edgeMin B
  let c := edgeMin C
  ⟨fun i j => N^3 * (A i j - a).toNat + i.val*N^2,
   fun j k => N^3 * (B j k - b).toNat + j.val*N,
   fun k i => N^3 * (C k i - c).toNat + k.val⟩

def original (A B C : Edge N) (p : Coord N) : Int := total A B C p.1 p.2.1 p.2.2

def translated (A B C : Edge N) (p : Coord N) : Nat :=
  (A p.1 p.2.1 - edgeMin A).toNat + (B p.2.1 p.2.2 - edgeMin B).toNat +
    (C p.2.2 p.1 - edgeMin C).toNat

theorem translated_eq (A B C : Edge N) (p : Coord N) :
    (translated A B C p : Int) = original A B C p - (edgeMin A + edgeMin B + edgeMin C) := by
  have ha := edgeMin_le A p.1 p.2.1
  have hb := edgeMin_le B p.2.1 p.2.2
  have hc := edgeMin_le C p.2.2 p.1
  simp only [translated,original,total,Int.natCast_add]
  omega

def label (p : Coord N) : Nat := p.2.2.val + N*(p.2.1.val + N*p.1.val)

private theorem pair_lt {s upper : Nat} (i : Fin N) (hs : s < upper) :
    i.val + N*s < N * upper := by
  have hm := Nat.mul_le_mul_left N (show s+1 ≤ upper from hs)
  rw [Nat.mul_succ] at hm
  omega

theorem label_lt (p : Coord N) : label p < N^3 := by
  have h := pair_lt p.2.2 (pair_lt p.2.1 p.1.isLt)
  simpa only [label, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc] using h

theorem encoded_eq (A B C : Edge N) (p : Coord N) :
    value (encode A B C) 0 p = label p + N^3 * translated A B C p := by
  simp only [value,encode,Nat.shiftRight_zero,label,translated,Nat.mul_add]
  rw [Nat.mul_comm p.2.1.val N, show p.1.val*N^2 = N*(N*p.1.val) by
    rw [Nat.pow_succ, Nat.pow_one]; ac_rfl]
  omega

def digit (hN : 0 < N) (n : Nat) : Fin N := ⟨n%N,Nat.mod_lt n hN⟩

def decode (hN : 0 < N) (m : Nat) : Coord N :=
  let t := m % N^3
  (digit hN (t/N/N), digit hN (t/N), digit hN t)

private theorem unpair (hN : 0 < N) (i : Fin N) (a : Nat) :
    (i.val+N*a) / N = a ∧ digit hN (i.val+N*a) = i := by
  have h := (Nat.div_mod_unique hN).mpr
    (show i.val + N*a = i.val + N*a ∧ i.val < N from ⟨rfl,i.isLt⟩)
  exact ⟨h.1,Fin.ext h.2⟩

theorem decode_encoded (hN : 0 < N) (A B C : Edge N) (p : Coord N) :
    decode hN (value (encode A B C) 0 p) = p := by
  unfold decode
  rw [encoded_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (label_lt p)]
  obtain ⟨h₁,h₂⟩ := unpair hN p.2.2 (p.2.1.val + N*p.1.val)
  obtain ⟨h₃,h₄⟩ := unpair hN p.2.1 p.1.val
  have h₅ : digit hN p.1.val = p.1 := Fin.ext (Nat.mod_eq_of_lt p.1.isLt)
  simp only [label,h₁,h₂,h₃,h₄,h₅]

theorem encoded_le (hN : 0 < N) (A B C : Edge N) {p q : Coord N}
    (le : value (encode A B C) 0 p ≤ value (encode A B C) 0 q) :
    original A B C p ≤ original A B C q ∧
      (original A B C p = original A B C q → label p ≤ label q) := by
  have eq (i : Coord N) : value (encode A B C) 0 i / N^3 = translated A B C i :=
    ((Nat.div_mod_unique (Nat.pow_pos hN)).mpr
      ⟨(encoded_eq A B C i).symm,label_lt i⟩).1
  have d := Nat.div_le_div_right (c := N^3) le
  rw [eq,eq] at d
  have hp := translated_eq A B C p
  have hq := translated_eq A B C q
  refine ⟨by omega, ?_⟩
  intro e
  rw [encoded_eq,encoded_eq,show translated A B C p = translated A B C q by omega] at le
  omega

/-- Check the candidate against the encoded weights even after a bad draw. -/
def verify (hN : 0 < N) (x : Block N) (result : Option Nat) : Option (Coord N) :=
  result.bind fun m =>
    let p := decode hN m
    if value x 0 p = m then some p else none

theorem verify_sound (hN : 0 < N) (x : Block N) {m : Option Nat} {p : Coord N}
    (ok : verify hN x m = some p) :
    m = some (value x 0 p) ∧ decode hN (value x 0 p) = p := by
  obtain ⟨v,rfl,h⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at h
  split at h
  · next he =>
    obtain rfl := Option.some.inj h
    rw [he]
    exact ⟨rfl,rfl⟩
  · contradiction

/-- The least encoded value decodes to a genuine optimum, with ties
settled by the least base-N label. -/
theorem recover (hN : 0 < N) (A B C : Edge N) :
    let x := encode A B C
    ∃ p, verify hN x (some (minimum x 0)) = some p ∧
      ∀ q, original A B C p ≤ original A B C q ∧
        (original A B C p = original A B C q → label p ≤ label q) := by
  intro x
  obtain ⟨⟨p,hp⟩,best⟩ := minimum_spec hN x 0
  refine ⟨p,?_,fun q => encoded_le hN A B C (Nat.le_trans (Nat.le_of_eq hp) (best q))⟩
  rw [← hp]
  simp [verify, show decode hN (value x 0 p) = p from decode_encoded hN A B C p]

/-! ## Sizes computed from the three encoded edge families -/

def highest (x : Block N) : Nat :=
  (entries x.ab ++ entries x.bc ++ entries x.ca).max?.getD 0

def height (x : Block N) : Nat := (highest x).log2 + 1

theorem height_spec (x : Block N) : Fits x (height x) := by
  have large (a : Nat) (ha : a ∈ entries x.ab ++ entries x.bc ++ entries x.ca) : a < 2^height x := by
    have le : a ≤ highest x := by
      unfold highest
      cases e : (entries x.ab ++ entries x.bc ++ entries x.ca).max? with
      | none =>
        rw [List.max?_eq_none_iff.mp e] at ha
        contradiction
      | some m => exact (List.max?_eq_some_iff.mp e).2 _ ha
    exact Nat.lt_of_le_of_lt le Nat.lt_log2_self
  intro i j
  exact ⟨large _ (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (entries_mem x.ab i j))))),
    large _ (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (entries_mem x.bc i j))))),
    large _ (List.mem_append.mpr (.inr (entries_mem x.ca i j)))⟩

def padSize (n h : Nat) : Nat := 2^((max 2 (max n h) - 1).log2 + 1)

theorem padSize_spec (n h : Nat) :
    n ≤ padSize n h ∧ 2 ≤ padSize n h ∧ h ≤ padSize n h ∧
      (∃ j, padSize n h = 2^j) ∧ padSize n h < 2 * max 2 (max n h) ∧
      ∀ j, max 2 (max n h) ≤ 2^j → padSize n h ≤ 2^j := by
  let s := max 2 (max n h) - 1
  have pos : s ≠ 0 := by unfold s; omega
  have low : s < padSize n h := Nat.lt_log2_self
  have high : padSize n h ≤ 2*s := by
    change 2^(s.log2+1) ≤ 2*s
    rw [Nat.pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.log2_self_le pos)
  have small (j : Nat) (hj : max 2 (max n h) ≤ 2^j) : padSize n h ≤ 2^j :=
    Nat.pow_le_pow_right (by decide) ((Nat.log2_lt pos).mpr (show s < 2^j by unfold s; omega))
  unfold s at low high
  exact ⟨by omega,by omega,by omega,⟨_,rfl⟩,by omega,small⟩

/-- A single mathematical trial of the actual AVW tests for signed
weights. The only random input is r, below P^10 times 2^(h+3). -/
def solve (hN : 0 < N) (A B C : Edge N) (r : Nat)
    (code : List Instr) (b : Nat) (T : Nat → Nat) : Option (Coord N) :=
  let x := encode A B C
  let h := height x
  let P := padSize N h
  let W := b * (Nat.log2 P + 1)
  verify hN x (trial (askWord hN x P (2^(h+3)) r code W (T P)) h)

/-- The same word-RAM witness and slope serve every signed input.
On at least 11/16 of the multipliers the adaptive trial returns the
first minimum of the original integer objective. No degree bound on the
original weights is assumed. All lengths here are mathematical lengths,
not costs on the target log-cost RAM. -/
theorem signed_minimum (h19 : EndStatement.Theorem_19) :
    ∃ (code : List Instr) (b : Nat) (T : Nat → Nat), BigO T (3 - ε_T) ∧
    ∀ (N : Nat) (hN : 0 < N) (A B C : Edge N),
    let x := encode A B C
    let h := height x
    let P := padSize N h
    let W := b * (Nat.log2 P + 1)
    let D := 2^(h+3)
    let failures := bad (P^10) D (truePath x h)
    16 * failures.length ≤ 5 * (P^10 * D) ∧
    ∀ r : Nat, r < P^10*D → r ∉ failures →
      SolvedOnPath hN x h P D r code W (T P) ∧
      ∃ p, solve hN A B C r code b T = some p ∧
        ∀ q, original A B C p ≤ original A B C q ∧
          (original A B C p = original A B C q → label p ≤ label q) := by
  obtain ⟨code,b,T,hT,run⟩ := block_minimum h19
  refine ⟨code,b,T,hT,?_⟩
  intro N hN A B C x h P W D failures
  obtain ⟨fit,hp,hle,power,_⟩ := padSize_spec N h
  obtain ⟨count,go⟩ := run N P h hN fit hp hle power x (height_spec x)
  refine ⟨count,?_⟩
  intro r hr good
  obtain ⟨halts,hmin⟩ := go r hr good W (Nat.le_refl _)
  obtain ⟨p,ok,best⟩ := recover hN A B C
  refine ⟨halts,p,?_,best⟩
  change verify hN x (trial (askWord hN x P D r code W (T P)) h) = some p
  rw [hmin]
  exact ok


/-! ## A reusable contract for a specified solver on every draw -/

/-- Only the padded input sizes are used. T is an observation bound on
the word execution. Its computation is not charged here. -/
def Decides (code : List Instr) (b : Nat) (T : Nat → Nat) : Prop :=
  ∀ (P : Nat), 2 ≤ P → ∀ y : ExactTriangle.Instance P,
    (∀ a ∈ ExactTriangle.input y, a.natAbs ≤ P^11) →
    ∀ W, b * (Nat.log2 P + 1) ≤ W → ExactTriangle.SolvedBy y code W (T P)

def AllQueries (hN : 0 < N) (x : Block N) (P D : Nat)
    (code : List Instr) (W fuel : Nat) : Prop :=
  ∀ (r l m : Nat), ∀ rhs ∈ targets (blocks P),
    ExactTriangle.SolvedBy (input hN x P D r l m rhs) code W fuel

/-- Even on a false-positive path, the queries are legal signed inputs.
There is no condition on the multiplier, level or target. -/
theorem all_queries {code : List Instr} {b W D : Nat} {T : Nat → Nat}
    (sol : Decides code b T) (hN : 0 < N) (x : Block N) (hp : 2 ≤ P) (hd : 0 < D)
    (hw : b * (Nat.log2 P + 1) ≤ W) : AllQueries hN x P D code W (T P) := by
  intro r l m rhs hr
  have bound (A : Edge N) := hash_range hp (show 0 < (D : Int) by omega) r A
  exact sol P hp _ (weights hN hp (bound (firstEdge x l m)) (bound (secondEdge x l))
    (bound (thirdEdge x l)) hr) W hw

theorem exact_on_path {code : List Instr} {W fuel r : Nat} {hN : 0 < N} {x : Block N}
    (fit : N ≤ P) (hp : 2 ≤ P) (all : AllQueries hN x P (2^(h+3)) code W fuel)
    (hr : r < P^10 * 2^(h+3)) (good : r ∉ bad (P^10) (2^(h+3)) (truePath x h)) :
    OnPath x h (askWord hN x P (2^(h+3)) r code W fuel) := by
  intro l hl o ho m
  let D := 2^(h+3)
  let A := firstEdge x l m
  let B := secondEdge x l
  let C := thirdEdge x l
  let f := hashEdges (N := N) P D r
  have hd : 0 < D := Nat.two_pow_pos _
  have bound (E : Edge N) := hash_range hp (show 0 < (D : Int) by omega) r E
  have five : 5 ≤ P^10 := Nat.le_trans (by decide : 5 ≤ 2^10) (Nat.pow_le_pow_left hp 10)
  have correct (i j k : Fin N) :
      passes (blocks P) (total (f A) (f B) (f C) i j k) ↔ value x l (i,j,k) = m :=
    (outside_bad five hd hr good _ (truePath_mem x hl ho (i,j,k))).trans (zero_iff x l m i j k)
  have verdict :
      (∃ rhs ∈ targets (blocks P), accepts (input hN x P D r l m rhs) code W fuel) ↔
      (∃ rhs ∈ targets (blocks P), ExactTriangle.yes (input hN x P D r l m rhs)) := by
    constructor
    · rintro ⟨rhs,hq,ok⟩
      exact ⟨rhs,hq,(accepts_iff (all r l m rhs hq)).mp ok⟩
    · rintro ⟨rhs,hq,ok⟩
      exact ⟨rhs,hq,(accepts_iff (all r l m rhs hq)).mpr ok⟩
  rw [askWord_iff]
  refine verdict.trans ((tests_iff hN fit (blocks_ge hp) (bound A) (bound B) (bound C)).trans ?_)
  constructor
  · rintro ⟨i,j,k,passed⟩
    exact ⟨(i,j,k),(correct i j k).mp passed⟩
  · rintro ⟨⟨i,j,k⟩,eq⟩
    exact ⟨i,j,k,(correct i j k).mpr eq⟩

/-- Per-input contract for a named code constant. The very same word
program and word size serve every multiplier, including bad ones. -/
def SignedTrial (code : List Instr) (b : Nat) (T : Nat → Nat)
    (hN : 0 < N) (A B C : Edge N) : Prop :=
  let x := encode A B C
  let h := height x
  let P := padSize N h
  let W := b * (Nat.log2 P + 1)
  let D := 2^(h+3)
  let failures := bad (P^10) D (truePath x h)
  AllQueries hN x P D code W (T P) ∧
  16 * failures.length ≤ 5 * (P^10 * D) ∧
  ∀ r : Nat, r < P^10*D → r ∉ failures →
    ∃ p, solve hN A B C r code b T = some p ∧
      ∀ q, original A B C p ≤ original A B C q ∧
        (original A B C p = original A B C q → label p ≤ label q)

theorem signed_trial_of_decides {code : List Instr} {b : Nat} {T : Nat → Nat}
    (sol : Decides code b T) (hN : 0 < N) (A B C : Edge N) :
    SignedTrial code b T hN A B C := by
  unfold SignedTrial
  intro x h P W D failures
  obtain ⟨fit,hp,hle,power,_⟩ := padSize_spec N h
  have hx := height_spec x
  have count := block_failure hp fit hle power (truePath x h)
    (Nat.le_of_eq (truePath_length x h)) (truePath_small hN hx)
  have all := all_queries sol hN x hp (show 0 < D from Nat.two_pow_pos _) (Nat.le_refl _)
  refine ⟨all,count,?_⟩
  intro r hr good
  have step := exact_on_path fit hp all hr good
  have path := trial_correct hN hx step
  obtain ⟨p,ok,best⟩ := recover hN A B C
  refine ⟨p,?_,best⟩
  change verify hN x (trial (askWord hN x P D r code W (T P)) h) = some p
  rw [path]
  exact ok

theorem uniform_signed_trial (h19 : EndStatement.Theorem_19) :
    ∃ (code : List Instr) (b : Nat) (T : Nat → Nat), BigO T (3 - ε_T) ∧
    ∀ (N : Nat) (hN : 0 < N) (A B C : Edge N), SignedTrial code b T hN A B C := by
  obtain ⟨code,b,T,hT,sol⟩ := forWeightEleven h19
  have decideAll : Decides code b T := fun P _ => sol P
  exact ⟨code,b,T,hT,fun _ => signed_trial_of_decides decideAll⟩


/-! ## Counting the successful outcomes of the actual trial -/

/-- An observation for analysis. The trial does not enumerate all triples. -/
def success (hN : 0 < N) (A B C : Edge N) (code : List Instr) (b : Nat)
    (T : Nat → Nat) (r : Nat) : Bool :=
  match solve hN A B C r code b T with
  | none => false
  | some p => (positions N).all (fun q => decide (original A B C p ≤ original A B C q))

theorem success_iff (hN : 0 < N) (A B C : Edge N) (code : List Instr) (b : Nat)
    (T : Nat → Nat) (r : Nat) :
    success hN A B C code b T r = true ↔
      ∃ p, solve hN A B C r code b T = some p ∧ ∀ q, original A B C p ≤ original A B C q := by
  unfold success
  cases solve hN A B C r code b T with
  | none => simp
  | some p => simp [List.all_eq_true, mem_positions]

private theorem count_complement {M : Nat} {fail : Nat → Bool} (win : Nat → Bool)
    (count : 16 * ((List.range M).filter fail).length ≤ 5*M)
    (h : ∀ r, r < M → r ∉ (List.range M).filter fail → win r = true) :
    11*M ≤ 16*((List.range M).countP win) := by
  have total := List.length_eq_countP_add_countP fail (l := List.range M)
  have good : (List.range M).countP (fun r => decide (¬ fail r = true)) ≤
      (List.range M).countP win := by
    apply List.countP_mono_left
    intro r hr ok
    exact h r (List.mem_range.mp hr) fun f => of_decide_eq_true ok (List.mem_filter.mp f).2
  rw [List.length_range] at total
  rw [← List.countP_eq_length_filter] at count
  omega

theorem SignedTrial.success_count {code : List Instr} {b : Nat} {T : Nat → Nat}
    {hN : 0 < N} {A B C : Edge N} (cert : SignedTrial code b T hN A B C) :
    let h := height (encode A B C)
    let M := (padSize N h)^10 * 2^(h+3)
    11*M ≤ 16*((List.range M).countP (success hN A B C code b T)) := by
  intro h M
  obtain ⟨_,bound,good⟩ := cert
  refine count_complement _ bound ?_
  intro r hr ok
  obtain ⟨p,found,best⟩ := good r hr ok
  exact (success_iff ..).mpr ⟨p,found,fun q => (best q).1⟩

/-- A single code constant and slope suffice both for unconditional
termination of the hashed word queries and for the finite success count. -/
theorem signed_success (h19 : EndStatement.Theorem_19) :
    ∃ (code : List Instr) (b : Nat) (T : Nat → Nat), BigO T (3 - ε_T) ∧
    ∀ (N : Nat) (hN : 0 < N) (A B C : Edge N),
      let h := height (encode A B C)
      let M := (padSize N h)^10 * 2^(h+3)
      SignedTrial code b T hN A B C ∧
      11*M ≤ 16*((List.range M).countP (success hN A B C code b T)) := by
  obtain ⟨code,b,T,hT,all⟩ := uniform_signed_trial h19
  exact ⟨code,b,T,hT,fun N hN A B C =>
    ⟨all N hN A B C,(all N hN A B C).success_count⟩⟩

end CVP.Checks.AVW.Minimum
