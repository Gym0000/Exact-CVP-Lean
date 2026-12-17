import ExactCVP.ReleaseOriginalHit
import ExactCVP.ReleaseCoverProb
import ExactCVP.ReleaseGrid

/-!
# Executable stopped loop on integer vectors

Compare the finite coordinate lists directly. The correctness lemmas compare
entire transitions, including their states and the ordered burst of edges,
to the online pairing semantics from CVP.PairStream.
-/

namespace CVPRelease.Front

open CVP CVP.PairStream CVP.IntegerAveraging CVP.BinaryFiber

/-- Number of routed records supplied to a tree. -/
def arrivals (n d w : ℕ) : ℕ := Nat.pow 2 (n-d+4*w)

/-- Upper bound on emitted roots, counting repetitions. -/
def cap (a₀ d w : ℕ) : ℕ := Nat.pow 2 (a₀+19*d+4*w)

abbrev Bits (B : ℕ) := Fin B → Bool
abbrev Sampler (d m n B : ℕ) := Maps (15*d) m → Bits B → Vec n
abbrev Run (d m N n : ℕ) := Maps (15*d) m × Cover.Batch N n

variable {N n d m : ℕ} {α β σ κ : Type*}

/-- The four cases of a middle slot. A closed slot remains closed. -/
def slotStep (s : Slot α) (x : α ⊕ α) : Slot α × List (α × α) :=
  match s with
  | .vacant => Sum.elim (fun a => (.waitingLeft a, [])) (fun b => (.waitingRight b, [])) x
  | .waitingLeft a => Sum.elim (fun _ => (s, [])) (fun b => (.closed, [(a,b)])) x
  | .waitingRight b => Sum.elim (fun a => (.closed, [(a,b)])) (fun _ => (s, [])) x
  | .closed => (.closed, [])

theorem slotStep_eq : (slotStep : Slot α → _) = middleStep := by
  funext s x
  cases s <;> cases x <;> rfl

/-- Store by a Boolean comparison so no decision procedure on functions is needed. -/
def store (same : κ → κ → Bool) (step : σ → α → σ × List β) (s : κ → σ) (p : κ × α) :
    (κ → σ) × List (κ × β) :=
  let t := step (s p.1) p.2
  (fun k => bif same k p.1 then t.1 else s k, t.2.map (Prod.mk p.1))

theorem store_eq [DecidableEq κ] {same : κ → κ → Bool}
    (ok : ∀ i j, same i j = true ↔ i = j) (step : σ → α → σ × List β) :
    store same step = keyed step := by
  funext s p
  refine Prod.ext (funext fun k => ?_) rfl
  simp only [store, keyed, Function.update_apply]
  by_cases eq : k = p.1
  · rw [(ok ..).mpr eq, ite_eq_left eq]; rfl
  · rw [Bool.eq_false_iff.mpr (mt (ok ..).mp eq), ite_eq_right eq]; rfl

def sameRoot (i j : RootKey N (Vec n)) : Bool :=
  decide (i.1 = j.1 ∧ List.ofFn i.2 = List.ofFn j.2)

def sameMid (i j : MidKey N (Vec n)) : Bool :=
  decide (i.1 = j.1 ∧ i.2.1 = j.2.1 ∧ sameRoot i.2.2 j.2.2 = true)

theorem sameRoot_iff (i j : RootKey N (Vec n)) : sameRoot i j = true ↔ i = j := by
  rw [sameRoot, decide_eq_true_eq, List.ofFn_inj, Prod.ext_iff]

theorem sameMid_iff (i j : MidKey N (Vec n)) : sameMid i j = true ↔ i = j := by
  rw [sameMid, decide_eq_true_eq, sameRoot_iff, Prod.ext_iff (x:=i), Prod.ext_iff (x:=i.2)]

variable (rules : Rules (Vec n) (Vec n))

/-- Follow the inner route until blocked or until a root arrival is available. -/
def ascend (r : Digit N) :
    List (Digit N) → Vec n → Middle N (Vec n) (Vec n) →
      Middle N (Vec n) (Vec n) × Option (RootEvent N (Vec n) (Vec n))
  | [], x, s => (s, some ((r.1, rules.key 0 x), onSide r.2 x))
  | i :: is, x, s =>
    let j := is.length + 1
    let key : MidKey N (Vec n) := (r, is, i.1, rules.key j x)
    let p := store sameMid slotStep s (key, onSide i.2 x)
    match p.2 with
    | [] => (p.1, none)
    | (_, a, b) :: _ => ascend r is (rules.combine j a b) p.1

theorem ascend_eq (r : Digit N) : ascend rules r = climb rules r := by
  funext is
  induction is with
  | nil => rfl
  | cons i is ih =>
    funext x s
    rw [ascend, climb, store_eq sameMid_iff, slotStep_eq, ih]
    split <;> rename_i h <;> rw [h]

/-- Limit the opposite bucket to the remaining root budget before pairing. -/
def advance (limit : List (Vec n) → List (Vec n)) (s : Tree N (Vec n) (Vec n))
    (x : Record N (Vec n)) : Tree N (Vec n) (Vec n) × List (Edge N (Vec n) (Vec n)) :=
  let p := ascend rules x.rootDigit x.inner x.value s.slots
  match p.2 with
  | none => (⟨p.1, s.buckets⟩, [])
  | some arrival =>
    let q := store sameRoot (PairStream.root limit) s.buckets arrival
    (⟨p.1, q.1⟩, q.2)

theorem advance_eq (limit : List (Vec n) → List (Vec n)) :
    advance (N:=N) rules limit = push rules limit := by
  funext s x
  rw [advance, ascend_eq, store_eq sameRoot_iff, push]
  split <;> rename_i h <;> rw [h]

/-- Consume at most T records and emit at most C roots, stopping at either bound. -/
def loop : ℕ → ℕ → Tree N (Vec n) (Vec n) → Cover.Batch N n → List (Vec n)
  | 0, _, _, _ => []
  | _ + 1, 0, _, _ => []
  | _ + 1, _ + 1, _, [] => []
  | T+1, C+1, s, x :: xs =>
    let y := advance rules (List.take (C+1)) s x
    y.2.map (emit rules) ++ loop T (C+1-y.2.length) y.1 xs

theorem loop_eq (T C : ℕ) (s : Tree N (Vec n) (Vec n)) (xs : Cover.Batch N n) :
    loop rules T C s xs = (limited rules T C s xs).2.map (emit rules) := by
  induction T generalizing C s xs with
  | zero => rfl
  | succ T ih =>
    cases C with
    | zero => rfl
    | succ C =>
      cases xs with
      | nil => rfl
      | cons x xs => simp only [loop, limited, advance_eq, List.map_append, ih]

/-- The coordinate change is a plain integer function. In particular it
does not require an inverse on the real ambient space during execution. -/
abbrev Split (d m n : ℕ) := Vec n → (Fin (15*d) ⊕ Fin m) → ℤ
abbrev Order (d m n : ℕ) := Fin n → Fin (15*d) ⊕ Fin m

/-- Shear by the canonical binary lift and reduce at the current visit count. -/
def key (split : Split d m n) (order : Order d m n) (M : Maps (15*d) m)
    (j : ℕ) (z : Vec n) : Vec n :=
  let y := split z
  fun i => match order i with
  | .inl u =>
    let row := List.ofFn fun v : Fin m => ((M u v : Fin 2).val : ℤ) * y (.inr v)
    (y (.inl u) - row.foldr (· + ·) 0) % (2 * Int.pow 2 (CircleKeys.visits d j u))
  | .inr v => y (.inr v) % 2

/-- A single tree, using no proof-valued input to test keys. -/
def runTree (split : Split d m n) (order : Order d m n) (a₀ w : ℕ) (r : Run d m N n) :=
  loop (IntegerTree.rules (key split order r.1)) (arrivals n d w) (cap a₀ d w) initial r.2

/-- Preserve order and multiplicities across the fresh tree states. -/
def runForest (split : Split d m n) (order : Order d m n) (a₀ w : ℕ)
    (h : List (Run d m N n)) := h.flatMap (runTree split order a₀ w)

/-- Even an arbitrary integer coordinate function cannot bypass the root cap. -/
theorem runTree_length (split : Split d m n) (order : Order d m n) (a₀ w : ℕ)
    (r : Run d m N n) : (runTree split order a₀ w r).length ≤ cap a₀ d w := by
  rw [runTree, loop_eq, List.length_map]
  exact (limited_bounds ..).2.1

theorem runForest_length (split : Split d m n) (order : Order d m n) (a₀ w : ℕ)
    (h : List (Run d m N n)) :
    (runForest split order a₀ w h).length ≤ h.length * cap a₀ d w := by
  induction h with
  | nil => simp [runForest]
  | cons r h ih =>
    rw [runForest, List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul,
      Nat.add_comm]
    exact Nat.add_le_add ih (runTree_length split order a₀ w r)

/-- Execute the stopped integer tree with its own shear, on any supplied batch. -/
def one {G : Type*} [AddCommGroup G]
    (e : G ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ)) (b : G ≃+ Vec n)
    (order : Fin n ≃ Fin (15*d) ⊕ Fin m) (a₀ w : ℕ) (r : Run d m N n) : List (Vec n) :=
  runTree (fun z => e.toEquiv.toFun (b.toEquiv.invFun z)) order.toFun a₀ w r

/-- Every execution starts from a new tree state. No root is deduplicated. -/
def roots {G : Type*} [AddCommGroup G]
    (e : G ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ)) (b : G ≃+ Vec n)
    (order : Fin n ≃ Fin (15*d) ⊕ Fin m) (a₀ w : ℕ) (h : List (Run d m N n)) :=
  h.flatMap (one e b order a₀ w)

section Specification

variable {G : Type*} [AddCommGroup G] (e : G ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ))
    (b : G ≃+ Vec n) (order : Fin n ≃ Fin (15*d) ⊕ Fin m)

theorem key_eq (M : Maps (15*d) m) :
    key (fun z => e (b.symm z)) order M = CircleKeys.vectorKey e M b order := by
  funext j z i
  unfold key CircleKeys.vectorKey CircleKeys.pairKey
  cases order i with
  | inl u =>
    simp only [← List.sum_eq_foldr, List.sum_ofFn]
    rfl
  | inr v =>
    simp only [CircleKeys.shear, AddEquiv.coe_mk, Equiv.coe_fn_mk, Sum.elim_inr,
      CircleKeys.factor, mul_one]

/-- The executed list is exactly the reference list in TreeHit.hit, on every
input history, including paths and marks outside the sampler support. -/
theorem one_eq_capped (a₀ w : ℕ) (r : Run d m N n) :
    one e b order a₀ w r =
      capped (CircleTree.rules e r.1 b order) (arrivals n d w) (cap a₀ d w) r.2 := by
  change runTree (fun z => e (b.symm z)) order a₀ w r = _
  rw [runTree, key_eq, loop_eq]
  rfl

theorem runForest_eq (a₀ w : ℕ) (h : List (Run d m N n)) :
    runForest (fun z => e (b.symm z)) order a₀ w h = roots e b order a₀ w h := rfl

end Specification
end CVPRelease.Front
