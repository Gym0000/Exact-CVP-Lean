import ExactCVP.ReleaseOutStreamPlaced

/-!
# Resident external arrays

All inputs below are integer words. In particular a rational contributes
two ordinary words, and the dimension fields must be present in RAM.
No bit buffer is supplied by the caller.
-/

namespace CVPRelease.OutStream

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open CVPBase.Encoding Pilot.B

variable {w : Window} {m : Memory} {a p k r n : ℕ} {xs ys : List ℤ}

theorem widths_append (left : Widths xs k) (right : Widths ys k) : Widths (xs ++ ys) k := by
  intro z hz
  exact (List.mem_append.mp hz).elim (left z) (right z)

theorem words_append (left : WordsAt m a xs) (right : WordsAt m (a+xs.length) ys) :
    WordsAt m a (xs ++ ys) := by
  induction xs generalizing a with
  | nil => exact right
  | cons z zs ih =>
    obtain ⟨head, tail⟩ := wordsAt_cons.mp left
    apply wordsAt_cons.mpr
    refine ⟨head, ih tail ?_⟩
    rw [List.length_cons, show a+(zs.length+1) = a+1+zs.length by omega] at right
    exact right

/-- An explicit field count can be used in both the register and layout. -/
theorem resident_runs (length : xs.length = n) (layout : Layout w false a p n k)
    (base : m 202 = (a : ℤ)) (count : m 203 = (n : ℤ)) (dest : m 204 = (p : ℤ))
    (data : WordsAt m a xs) (wide : Widths xs k) (width : k ≤ w.width) :
    Runs w stream m (ticks false n k) (writes p (1+(encode xs).length))
      (Complete m a p n (encode xs)) := by
  subst n
  exact stream_runs layout ⟨base, count, dest, data⟩ wide width

/-- The first field is the common dimension. AB and BC precede AC. -/
def zwtFields (A B C : Spec.Edge n) : List ℤ :=
  [(n : ℤ)] ++ Spec.rows A ++ Spec.rows B ++ Spec.rows C

def zwtCount (n : ℕ) := 1 + 3*(n*n)
def zwtWidth (n : ℕ) := 11*n.size

theorem zwt_length (A B C : Spec.Edge n) : (zwtFields A B C).length = zwtCount n := by
  simp [zwtFields, Wire.rows_length, zwtCount]
  omega

theorem zwt_data (A B C : Spec.Edge n) (dim : m a = (n : ℤ))
    (ab : WordsAt m (a+1) (Spec.rows A)) (bc : WordsAt m (a+1+n*n) (Spec.rows B))
    (ac : WordsAt m (a+1+n*n+n*n) (Spec.rows C)) : WordsAt m a (zwtFields A B C) := by
  apply words_append (words_append (words_append
    (wordsAt_cons.mpr ⟨dim, wordsAt_nil _ _⟩) ab) ?_) ?_
  · simpa only [List.length_append, List.length_singleton, Wire.rows_length, Nat.add_assoc] using bc
  · simpa only [List.length_append, List.length_singleton, Wire.rows_length, Nat.add_assoc] using ac

theorem edge_widths {A : Spec.Edge n} (bound : Spec.Bounded A) :
    Widths (Spec.rows A) (zwtWidth n) := by
  intro z hz
  obtain ⟨i, j, rfl⟩ := Wire.mem_rows.mp hz
  apply Nat.size_le.mpr
  apply (bound i j).trans_lt
  rw [zwtWidth, Nat.mul_comm, pow_mul]
  exact Nat.pow_lt_pow_left (Nat.lt_size_self n) (by decide)

theorem zwt_widths {A B C : Spec.Edge n}
    (ha : Spec.Bounded A) (hb : Spec.Bounded B) (hc : Spec.Bounded C) :
    Widths (zwtFields A B C) (zwtWidth n) := by
  have dim : Widths [(n : ℤ)] (zwtWidth n) := by
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    change n.size ≤ 11*n.size
    omega
  exact widths_append (widths_append (widths_append dim (edge_widths ha)) (edge_widths hb))
    (edge_widths hc)

/-- The public edge bound implies all operand widths, including at zero dimension. -/
theorem zwt_runs (A B C : Spec.Edge n) (ha : Spec.Bounded A) (hb : Spec.Bounded B)
    (hc : Spec.Bounded C) (layout : Layout w false a p (zwtCount n) (zwtWidth n))
    (base : m 202 = (a : ℤ)) (count : m 203 = (zwtCount n : ℤ)) (dest : m 204 = (p : ℤ))
    (data : WordsAt m a (zwtFields A B C)) (width : zwtWidth n ≤ w.width) :
    Runs w stream m (ticks false (zwtCount n) (zwtWidth n)) (writes p (1+(Spec.zwtBits A B C).length))
      (Complete m a p (zwtCount n) (Spec.zwtBits A B C)) :=
  resident_runs (zwt_length A B C) layout base count dest data (zwt_widths ha hb hc) width

theorem fraction_widths {qs : List ℚ}
    (h : ∀ q ∈ qs, q.num.natAbs.size ≤ k ∧ q.den.size ≤ k) :
    Widths (Spec.fractions qs) k := by
  induction qs with
  | nil => exact fun _ hz => False.elim (List.not_mem_nil hz)
  | cons q qs ih =>
    obtain ⟨num, den⟩ := h q List.mem_cons_self
    rw [Wire.fractions_cons, widths_cons, widths_cons]
    exact ⟨num, den, ih (fun t ht => h t (List.mem_cons_of_mem _ ht))⟩

theorem basis_widths (B : Spec.Basis r n) (hr : r.size ≤ k) (hn : n.size ≤ k)
    (entries : ∀ i j, (B i j).num.natAbs.size ≤ k ∧ (B i j).den.size ≤ k) :
    Widths (Spec.basisFields B) k := by
  change Widths ((r : ℤ) :: (n : ℤ) :: Spec.fractions (Spec.rows B)) k
  rw [widths_cons, widths_cons]
  refine ⟨hr, hn, fraction_widths ?_⟩
  intro q hq
  obtain ⟨i,j,rfl⟩ := Wire.mem_rows.mp hq
  exact entries i j

/-- The row-major rational library representation agrees word-for-word
with the field order used by the public encoder. -/
theorem fractions_rows_eq_qm (B : Spec.Basis r n) :
    Spec.fractions (Spec.rows B) = qm B := by
  simp [Spec.fractions, Spec.rows, qm, qw, List.flatMap_def, List.flatten_flatten, Function.comp_def]

theorem svp_data (B : Spec.Basis r n) (rows : m a = (r : ℤ)) (cols : m (a+1) = (n : ℤ))
    (entries : WordsAt m (a+2) (qm B)) : WordsAt m a (Spec.basisFields B) := by
  rw [Spec.basisFields, fractions_rows_eq_qm]
  exact wordsAt_cons.mpr ⟨rows, wordsAt_cons.mpr ⟨cols, entries⟩⟩

theorem svp_runs (B : Spec.Basis r n) (hr : r.size ≤ k) (hn : n.size ≤ k)
    (entries : ∀ i j, (B i j).num.natAbs.size ≤ k ∧ (B i j).den.size ≤ k)
    (layout : Layout w false a p (2+2*(r*n)) k) (base : m 202 = (a : ℤ))
    (count : m 203 = ((2+2*(r*n) : ℕ) : ℤ)) (dest : m 204 = (p : ℤ))
    (data : WordsAt m a (Spec.basisFields B)) (width : k ≤ w.width) :
    Runs w stream m (ticks false (2+2*(r*n)) k) (writes p (1+(Spec.svpBits B).length))
      (Complete m a p (2+2*(r*n)) (Spec.svpBits B)) :=
  resident_runs (Wire.basisFields_length B) layout base count dest data
    (basis_widths B hr hn entries) width

def cvpFields (B : Spec.Basis r n) (t : Fin r → ℚ) :=
  Spec.basisFields B ++ Spec.fractions (List.ofFn t)

theorem cvp_length (B : Spec.Basis r n) (t : Fin r → ℚ) :
    (cvpFields B t).length = 2+2*(r*n)+2*r := by
  rw [cvpFields, List.length_append, Wire.basisFields_length, Wire.fractions_length,
    List.length_ofFn]

theorem cvp_widths {B : Spec.Basis r n} {t : Fin r → ℚ} (bound : Wire.InputBounds B t k) :
    Widths (cvpFields B t) k := by
  apply widths_append (basis_widths B bound.rowBits bound.colBits bound.matrix)
  apply fraction_widths
  intro q hq
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
  exact bound.target i

theorem cvp_runs (B : Spec.Basis r n) (t : Fin r → ℚ) (bound : Wire.InputBounds B t k)
    (layout : Layout w false a p (2+2*(r*n)+2*r) k) (base : m 202 = (a : ℤ))
    (count : m 203 = ((2+2*(r*n)+2*r : ℕ) : ℤ)) (dest : m 204 = (p : ℤ))
    (data : WordsAt m a (cvpFields B t)) (width : k ≤ w.width) :
    Runs w stream m (ticks false (2+2*(r*n)+2*r) k) (writes p (1+(Spec.cvpBits B t).length))
      (Complete m a p (2+2*(r*n)+2*r) (Spec.cvpBits B t)) :=
  resident_runs (cvp_length B t) layout base count dest data (cvp_widths bound) width

end CVPRelease.OutStream

#print axioms CVPRelease.OutStream.zwt_widths
#print axioms CVPRelease.OutStream.zwt_runs
#print axioms CVPRelease.OutStream.svp_data
#print axioms CVPRelease.OutStream.svp_runs
#print axioms CVPRelease.OutStream.cvp_runs
