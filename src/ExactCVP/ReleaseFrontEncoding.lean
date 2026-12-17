import ExactCVP.ReleaseFrontBits

/-!
# Fixed bit budget for the whole experiment

Every record has B payload bits and k+1 route digits. The matrix block
is outside the record loop and inside the repetition loop.
-/

namespace CVPRelease.Front

open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.PairStream GDD.Prob

variable {α β : Type*} {a d m n B k w R : ℕ}

/-- Split a fixed string into r independent equal-width seeds. -/
def readList (f : Bits a → α) : (r : ℕ) → Bits (a*r) → List α
  | 0, _ => []
  | r+1, x =>
    let y := cut a (a*r) x
    f y.1 :: readList f r y.2

theorem readList_length (f : Bits a → α) (r : ℕ) (x : Bits (a*r)) :
    (readList f r x).length = r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [readList, List.length_cons, ih]

theorem map_readList (f : Bits a → α) (r : ℕ) :
    (Poisson.uniform (Bits (a*r))).map (readList f r) =
      iidList ((Poisson.uniform (Bits a)).map f) r := by
  induction r with
  | zero => exact (PMF.map_const ..).trans (iidList_zero _).symm
  | succ r ih =>
    rw [iidList_succ, ← ih]
    simp only [PMF.map_comp]
    exact map_cut f (fun i x => i :: readList f r x)

/-- Number of bits for the mark and its entire route. -/
def recordBits (B p : ℕ) : ℕ → ℕ
  | 0 => B + (p+1)
  | k+1 => recordBits B p k + (p+1)

theorem recordBits_eq (B p k : ℕ) : recordBits B p k = B + (k+1)*(p+1) := by
  induction k with
  | zero => simp [recordBits]
  | succ k ih => rw [recordBits, ih, Nat.succ_mul (k+1), Nat.add_assoc]

/-- Attach the outer digit last, preserving the leaf-to-root inner path. -/
def readRecord (p : ℕ) (f : Bits B → α) :
    (k : ℕ) → Bits (recordBits B p k) → Record (Nat.pow 2 p) α
  | 0, x =>
    let y := cut (p+1) B x
    Poisson.baseRecord (readDigit p y.1, f y.2)
  | k+1, x =>
    let y := cut (p+1) (recordBits B p k) x
    Poisson.attach (readDigit p y.1, readRecord p f k y.2)

theorem map_digit (p : ℕ) (f : Bits B → α) (g : Digit (2^p) × α → β) :
    (Poisson.uniform (Bits (B+(p+1)))).map
      (fun x => g (readDigit p (cut (p+1) B x).1, f (cut (p+1) B x).2)) =
      (Poisson.tagged (Digit (2^p)) ((Poisson.uniform (Bits B)).map f)).map g := by
  rw [map_cut (readDigit p) (fun i x => g (i, f x)), digit_uniform, Poisson.tagged, PMF.map_bind]
  simp only [PMF.map_comp]
  rfl

theorem map_readRecord (p : ℕ) (f : Bits B → α) (k : ℕ) :
    (Poisson.uniform (Bits (recordBits B p k))).map (readRecord p f k) =
      Poisson.routed (2^p) ((Poisson.uniform (Bits B)).map f) k := by
  induction k with
  | zero =>
    rw [Poisson.routed]
    exact map_digit p f Poisson.baseRecord
  | succ k ih =>
    rw [Poisson.routed, ← ih]
    exact map_digit p (readRecord p f k) Poisson.attach

/-- A routing digit uses this many group bits, then one side bit. -/
def groupBits (k : ℕ) : ℕ := 2*(k+1)

def groups (k : ℕ) : ℕ := Nat.pow 2 (groupBits k)

theorem groups_eq (k : ℕ) : groups k = 4^(k+1) := by
  rw [groups, Nat.pow_eq, groupBits, pow_mul, show (2:ℕ)^2 = 4 by decide]

instance groups_neZero (k : ℕ) : NeZero (groups k) :=
  ⟨by rw [groups_eq]; positivity⟩

def treeBits (d m n k w B : ℕ) : ℕ :=
  recordBits B (groupBits k) k * arrivals n d w + 15*d*m

def totalBits (d m n k w B R : ℕ) : ℕ := treeBits d m n k w B * R

/-- Exact random-bit allocation, including a new full matrix per repetition. -/
theorem totalBits_eq (d m n k w B R : ℕ) :
    totalBits d m n k w B R =
      R * (15*d*m + 2^(n-d+4*w) * (B + (k+1)*(2*(k+1)+1))) := by
  rw [totalBits, treeBits, recordBits_eq, groupBits, arrivals, Nat.pow_eq]
  ac_rfl

/-- Decode one entire execution. Only the selected matrix's sampler is evaluated. -/
def readTrial (k w : ℕ) (sample : Sampler d m n B)
    (x : Bits (treeBits d m n k w B)) : Run d m (groups k) n :=
  let y := cut (15*d*m) (recordBits B (groupBits k) k * arrivals n d w) x
  let M := readMatrix (15*d) m y.1
  (M, readList (readRecord (groupBits k) (sample M) k) (arrivals n d w) y.2)

/-- A single finite string suffices, including when R or B is zero. -/
def readHistory (k w R : ℕ) (sample : Sampler d m n B) :
    Bits (totalBits d m n k w B R) → List (Run d m (groups k) n) :=
  readList (readTrial k w sample) R

theorem history_length (sample : Sampler d m n B) (x : Bits (totalBits d m n k w B R)) :
    (readHistory k w R sample x).length = R := readList_length ..

theorem map_readTrial (k w : ℕ) (sample : Sampler d m n B) :
    (Poisson.uniform (Bits (treeBits d m n k w B))).map (readTrial k w sample) =
      trial (groups k) k w sample := by
  let f := fun M => readList (readRecord (groupBits k) (sample M) k) (arrivals n d w)
  refine (map_cut (readMatrix (15*d) m) (fun M x => (M, f M x))).trans ?_
  rw [matrix_uniform, trial]
  apply congrArg (Poisson.uniform _).bind
  funext M
  change (Poisson.uniform _).map (Prod.mk M ∘ f M) = _
  rw [← PMF.map_comp]
  unfold f batch
  rw [map_readList, map_readRecord, Routed.same_iid]
  rfl

/-- Exact distribution of the full history, before any deterministic processing. -/
theorem map_readHistory (k w R : ℕ) (sample : Sampler d m n B) :
    (Poisson.uniform (Bits (totalBits d m n k w B R))).map (readHistory k w R sample) =
      iidList (trial (groups k) k w sample) R := by
  exact (map_readList (readTrial k w sample) R).trans (congrArg (fun μ => iidList μ R)
    (map_readTrial k w sample))

end CVPRelease.Front
