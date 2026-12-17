import ExactCVP.ReleaseBurstPlaced

/-! Composition at a single continuation and accounting for a sequence of
arrival requests. The capacity is threaded through the actual minima. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Burst

variable {w : Window} {u p m B q k n : ℕ} {right : Bool} {i j : Fin u}
variable {a v : Memory} {row : Array (Fin u)} {xs : List (Fin u)}

/-- A continuation may use all the returned register and memory facts.
The sum here charges the fixed text even for a zero-length burst. -/
theorem burst_then {t : Text} {E : Finset ℕ} {post : Memory → Prop} {cost : ℕ}
    (lay : Layout w p row.size q B) (input : Input p row i right B q a)
    (wide : Fits w i (row.toList.take B))
    (next : ∀ v, SameOutside (footprint q (min B row.size)) a v →
      Result p row i right B q v → Runs w t v cost E post) :
    Runs w (.seq burst t) a (ticks (min B row.size)+cost)
      (footprint q (min B row.size) ∪ E) post :=
  (burst_run lay input wide).seq next

/-- One call in the outer traversal. The parent supplies the opposite
row as it stood immediately before the incoming event. -/
structure Request (u : ℕ) where
  p : ℕ
  row : Array (Fin u)
  i : Fin u
  right : Bool

def Request.ofRows (p : ℕ) (r : Chronology.Rows u) (i : Fin u) (right : Bool) : Request u :=
  ⟨p,opposite r right,i,right⟩

def Request.count (e : Request u) (B : ℕ) : ℕ := min B e.row.size

def Request.hits (e : Request u) (B : ℕ) : List (Chronology.Hit u) :=
  (Chronology.visit e.row (make e.right e.i) B 0).out

theorem Request.hits_length (e : Request u) (B : ℕ) : (e.hits B).length = e.count B := by
  simp [hits, visit_eq, count]

theorem Request.ofRows_eq (r : Chronology.Rows u) (right : Bool) (i : Fin u) (B p : ℕ) :
    let e := Request.ofRows p r i right
    e.hits B = (r.arrive right i B).2.out ∧ e.count B = (r.arrive right i B).2.reads := by
  simp [ofRows, hits, count, arrive_eq, visit_eq]

def counts (B : ℕ) : List (Request u) → List ℕ
  | [] => []
  | e :: es => e.count B :: counts (B-e.count B) es

def output (B : ℕ) : List (Request u) → List (Chronology.Hit u)
  | [] => []
  | e :: es => e.hits B ++ output (B-e.count B) es

def used (B : ℕ) (es : List (Request u)) : ℕ := (counts B es).foldr Nat.add 0

def bill (B : ℕ) (es : List (Request u)) : ℕ := ((counts B es).map ticks).foldr Nat.add 0

theorem add_fold (ns : List ℕ) : ns.foldr Nat.add 0 = ns.sum := by
  induction ns with
  | nil => rfl
  | cons k ks ih => rw [List.foldr_cons, ih, List.sum_cons]; rfl

theorem used_sum (B : ℕ) (es : List (Request u)) : used B es = (counts B es).sum :=
  add_fold _

theorem bill_sum (B : ℕ) (es : List (Request u)) :
    bill B es = ((counts B es).map ticks).sum :=
  add_fold _

theorem used_cons (e : Request u) (es : List (Request u)) (B : ℕ) :
    used B (e :: es) = e.count B + used (B-e.count B) es := by
  simp [used, counts]

theorem bill_cons (e : Request u) (es : List (Request u)) (B : ℕ) :
    bill B (e :: es) = ticks (e.count B) + bill (B-e.count B) es := by
  simp [bill, counts]

theorem output_length (B : ℕ) (es : List (Request u)) :
    (output B es).length = used B es := by
  induction es generalizing B with
  | nil => rfl
  | cons e es ih => rw [output, List.length_append, Request.hits_length, ih, used_cons]

theorem used_eq (B : ℕ) (es : List (Request u)) :
    used B es = min B (es.map (fun e => e.row.size)).sum := by
  induction es generalizing B with
  | nil => simp [used, counts]
  | cons e es ih =>
    rw [used_cons, ih, List.map_cons, List.sum_cons, Request.count]
    omega

theorem used_le (B : ℕ) (es : List (Request u)) : used B es ≤ B :=
  (used_eq B es).le.trans (min_le_left ..)

theorem counts_le (B : ℕ) (es : List (Request u)) : (counts B es).sum ≤ B :=
  (used_sum B es).ge.trans (used_le ..)

theorem bill_eq (B : ℕ) (es : List (Request u)) :
    bill B es = 8*es.length + 20*used B es := by
  induction es generalizing B with
  | nil => rfl
  | cons e es ih =>
    rw [bill_cons, ih, used_cons, List.length_cons, ticks]
    omega

theorem bill_le (B : ℕ) (es : List (Request u)) : bill B es ≤ 8*es.length + 20*B := by
  rw [bill_eq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 20 (used_le ..)) _

/-- The output at the next call starts at the returned cursor. -/
def Cursor (B q : ℕ) (a : Memory) : Prop := a 204 = (B : ℤ) ∧ a 205 = (q : ℤ)

theorem Return.cursor (h : Return B q n a) : Cursor (B-n) (q+3*n) a := ⟨h.quota,h.ptr⟩

theorem append_words {ys zs : List ℤ} (first : WordsAt a q ys)
    (last : WordsAt a (q+ys.length) zs) : WordsAt a q (ys ++ zs) := by
  induction ys generalizing q with
  | nil => exact last
  | cons y ys ih =>
    obtain ⟨head,tail⟩ := wordsAt_cons.mp first
    rw [List.cons_append, wordsAt_cons]
    rw [List.length_cons, show q+(ys.length+1) = q+1+ys.length by omega] at last
    exact ⟨head,ih tail last⟩

theorem append_output {hs gs : List (Chronology.Hit u)} (first : WordsAt a q (encode hs))
    (last : WordsAt a (q+3*hs.length) (encode gs)) : WordsAt a q (encode (hs ++ gs)) := by
  rw [show encode (hs ++ gs) = encode hs ++ encode gs from List.flatMap_append]
  exact append_words first (by rwa [encode_length])

end CVPRelease.Burst

