import ExactCVP.ReleaseWalkStateABI

/-!
# Verification and the four output words

The flat reader extracts base-N digits and checks three physical table
entries. The third table has CA orientation. A failed level and a failed
weight check both emit zeros, including in the otherwise unspecified
index registers.
-/

namespace CVPRelease.WalkState

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm (Memory bits)

variable {N P h r base dst : ℕ} {s : State} {m u : Memory}
  {hN : 0 < N} {x : Block N} {out : Option (Coord N)}

structure ResultWords where
  ok : Bool
  i : ℕ
  j : ℕ
  k : ℕ

def ResultWords.empty : ResultWords := ⟨false, 0, 0, 0⟩

def ResultWords.encode : Option (Coord N) → ResultWords
  | none => empty
  | some p => ⟨true, p.1.val, p.2.1.val, p.2.2.val⟩

structure ResultWords.At (w : ResultWords) (m : Memory) : Prop where
  status : m 250 = Verdict.word w.ok
  first : m 251 = (w.i : ℤ)
  second : m 252 = (w.j : ℤ)
  third : m 253 = (w.k : ℤ)

/-- Direct row-major reads, using only the descriptor and digit values. -/
def readSum (m : ℕ → ℤ) (N base i j k : ℕ) : ℤ :=
  m (base + i*N + j) + m (base + N*N + j*N + k) + m (base + N*N + N*N + k*N + i)

/-- Reference arithmetic for a leaf. There are no reads of encoded edges
when the level failed to select a child. -/
def checkWords (m : ℕ → ℤ) (N base : ℕ) : Option ℕ → ResultWords
  | none => .empty
  | some v =>
    let t := v % Nat.pow N 3
    let i := t / N / N % N
    let j := t / N % N
    let k := t % N
    if readSum m N base i j k = (v : ℤ) then ⟨true, i, j, k⟩ else .empty

/-- The full leaf reference consumes only the current word reader. -/
def selected (m : ℕ → ℤ) : ResultWords :=
  checkWords m (m 210).toNat (m 212).toNat (State.read m).candidate

theorem readSum_eq (enc : BlockABI.Encoded m base x) (p : Coord N) :
    readSum m N base p.1.val p.2.1.val p.2.2.val = (value x 0 p : ℤ) := by
  rw [readSum, enc.1 p.1 p.2.1, enc.2.1 p.2.1 p.2.2, enc.2.2 p.2.2 p.1]
  simp only [value, Nat.shiftRight_zero, Nat.cast_add]

theorem checkWords_eq (hN : 0 < N) (enc : BlockABI.Encoded m base x) (w : Option ℕ) :
    checkWords m N base w = ResultWords.encode (verify hN x w) := by
  cases w with
  | none => rfl
  | some v =>
    let p := decode hN v
    change (if readSum m N base p.1.val p.2.1.val p.2.2.val = (v : ℤ) then
        ResultWords.mk true p.1.val p.2.1.val p.2.2.val else ResultWords.empty) =
      ResultWords.encode (if value x 0 p = v then some p else none)
    simp only [readSum_eq enc, Nat.cast_inj]
    split <;> rfl

theorem selected_eq (hN : 0 < N) (a : s.At h P m) (params : Fixed m N P base dst h r)
    (enc : BlockABI.Encoded m base x) :
    selected m = ResultWords.encode (verify hN x s.candidate) := by
  rw [selected, params.dim, params.source, Int.toNat_natCast, Int.toNat_natCast, a.read]
  exact checkWords_eq hN enc _

theorem ResultWords.result (a : (ResultWords.encode out).At m) : BlockABI.Result m out := by
  cases out with
  | none => exact a.status
  | some p => exact ⟨a.status, a.first, a.second, a.third⟩

theorem ResultWords.bits_le (a : (ResultWords.encode out).At m) (fit : N ≤ P)
    (h : ℕ) (i : ℕ) (lo : 250 ≤ i) (hi : i ≤ 253) : bits (m i) ≤ width h P := by
  have zero := small_word (v := 0) (by decide) h P
  cases out with
  | none =>
    interval_cases i
    · rw [a.status]; exact zero
    · rw [a.first]; exact zero
    · rw [a.second]; exact zero
    · rw [a.third]; exact zero
  | some p =>
    obtain ⟨b,c,d⟩ := coord_bits fit h p
    interval_cases i
    · rw [a.status]; exact small_word (v := 1) (by decide) h P
    · rw [a.first]; exact b
    · rw [a.second]; exact c
    · rw [a.third]; exact d

/-- The current leaf fixes all four words. This includes rejected
candidates with a perfectly valid base-N label. -/
theorem Rep.selected (z : Rep (P := P) hN x h r s (.leaf out)) (a : s.At h P m)
    (params : Fixed m N P base dst h r) (enc : BlockABI.Encoded m base x) :
    WalkState.selected m = ResultWords.encode out := by
  rw [selected_eq hN a params enc, z.leaf.2]

/-- After copying the selected words into 250 through 253, the actual ABI
observer returns the original tree's leaf value. -/
theorem Rep.result (z : Rep (P := P) hN x h r s (.leaf out)) (a : s.At h P m)
    (params : Fixed m N P base dst h r) (enc : BlockABI.Encoded m base x)
    (written : (WalkState.selected m).At u) : BlockABI.Result u out ∧ BlockABI.observe N u = out := by
  rw [z.selected a params enc] at written
  exact ⟨ResultWords.result written, BlockABI.observe_result _ (ResultWords.result written)⟩

theorem Rep.success {p : Coord N} (z : Rep (P := P) hN x h r s (.leaf (some p))) :
    s.phase = .finish ∧ s.best = some (value x 0 p) ∧ decode hN (value x 0 p) = p := by
  obtain ⟨w, eq⟩ := verify_sound hN x z.leaf.2.symm
  unfold State.candidate at w
  split at w
  · next e => exact ⟨e, w, eq⟩
  · contradiction

/-- Exhaustive reasons for returning no point. A completed walk can be
rejected solely because its decoded edge sum differs from the candidate. -/
theorem Rep.failure (z : Rep (P := P) hN x h r s (.leaf none)) :
    (s.phase = .abort ∧ s.best = none) ∨
    (s.phase = .finish ∧ ∃ v, s.best = some v ∧ value x 0 (decode hN v) ≠ v) := by
  obtain ⟨stop, eq⟩ := z.leaf
  cases e : s.phase with
  | ask => contradiction
  | abort => exact .inl ⟨rfl, z.valid.abort e⟩
  | finish =>
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (z.valid.finish e).2
    refine .inr ⟨rfl, v, hv, ?_⟩
    intro valid
    simp [State.candidate, e, hv, verify, valid] at eq

#print axioms ResultWords.encode
#print axioms readSum
#print axioms checkWords
#print axioms selected
#print axioms selected_eq
#print axioms ResultWords.bits_le
#print axioms Rep.result
#print axioms Rep.success
#print axioms Rep.failure

end CVPRelease.WalkState
