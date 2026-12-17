module

public import CVPBase.Selection.BatchBounds

/-!
# Materializing the ordered correction candidates on the RAM

Registers 19 and 27 give the number of columns and rows of moves.
Registers 22, 24, 25 point to the destination, the current coefficients,
and the flattened moves. The loop writes in descending order, so each
recursive suffix of the path has a smaller upper bound on writes. The
zero-column case exits before the remainder instruction.
-/

@[expose] public section
namespace CVP.ResidentGenerate

open LinftySVP.Algorithm CVPBase.RAM CVPBase.Distance CVPBase.Selection

def code (e : ℕ) : Program := [
  .mul 0 27 19, .const 1 1, .jmpPos 0 (e+4), .jmpPos 1 (e+15),
  .sub 0 0 1, .emod 2 0 19, .add 3 24 2, .load 4 3,
  .add 5 25 0, .load 6 5, .add 6 6 6, .sub 4 4 6,
  .add 7 22 0, .store 7 4, .jmpPos 1 (e+2)]

@[simp] theorem code_length (e : ℕ) : (code e).length = 15 := rfl

def steps (n N : ℕ) := 12 * (N * n) + 4

def width (e n N dst cp up v : ℕ) : ℕ :=
  (e+15).size + n.size + N.size + (dst+N*n).size + (cp+N*n).size + (up+N*n).size + v + 2

structure Ports (m : Memory) (n dst cp up : ℕ) : Prop where
  cols : m 19 = ↑n
  dest : m 22 = ↑dst
  input : m 24 = ↑cp
  moves : m 25 = ↑up

structure Ready (m : Memory) (left : ℕ) : Prop where
  count : m 0 = ↑left
  unit : m 1 = 1

structure Fits (e n dst cp up left v w : ℕ) : Prop where
  target : (e + 15).size ≤ w
  cols : n.size ≤ w
  dest : (dst + left).size ≤ w
  input : (cp + left).size ≤ w
  moves : (up + left).size ≤ w
  values : v + 2 ≤ w

variable {P : Program} {e n N dst cp up left v w : ℕ} {m : Memory}

private theorem fetch (h : Structured.At P e (code e)) (i : ℕ) (op : Instr)
    (hi : (code e)[i]? = some op) : P[e + i]? = some op :=
  (h _ (List.getElem?_eq_some_iff.mp hi).choose).trans hi

theorem Fits.lower (f : Fits e n dst cp up (left+1) v w) : Fits e n dst cp up left v w :=
  ⟨f.target, f.cols, (Nat.size_le_size (Nat.le_succ _)).trans f.dest,
    (Nat.size_le_size (Nat.le_succ _)).trans f.input,
    (Nat.size_le_size (Nat.le_succ _)).trans f.moves, f.values⟩

theorem Fits.sizeLeft (f : Fits e n dst cp up left v w) : left.size ≤ w :=
  (Nat.size_le_size (Nat.le_add_left ..)).trans f.dest

theorem Fits.index (f : Fits e n dst cp up (left+1) v w) : (left % n).size ≤ w :=
  (Nat.size_le_size (Nat.mod_le ..)).trans f.lower.sizeLeft

private theorem price {x y : ℤ} (hx : bits x ≤ w) (hy : bits y ≤ w) :
    16 + (bits x + 1) * (bits y + 1) ≤ Row.rate w := by
  have h := Nat.mul_le_mul (Nat.add_le_add_right hx 1) (Nat.add_le_add_right hy 1)
  unfold Row.rate
  rw [sq]
  omega

theorem value_bits {x y : ℤ} (hx : bits x ≤ v) (hy : bits y ≤ v) :
    bits (x - 2 * y) ≤ v + 2 := by
  change (x - 2 * y).natAbs.size ≤ v + 2
  apply Nat.size_le.mpr
  have ha : x.natAbs < 2 ^ v := Nat.size_le.mp hx
  have hb : y.natAbs < 2 ^ v := Nat.size_le.mp hy
  have hs := Int.natAbs_sub_le x (2 * y)
  rw [Int.natAbs_mul, show (2:ℤ).natAbs = 2 from rfl] at hs
  rw [pow_add]
  omega

private theorem twice_bits {y : ℤ} (hy : bits y ≤ v) : bits (y + y) ≤ v+1 := by
  change (y+y).natAbs.size ≤ v+1
  apply Nat.size_le.mpr
  have hb : y.natAbs < 2 ^ v := Nat.size_le.mp hy
  have hs := Int.natAbs_add_le y y
  rw [pow_succ]
  omega

private theorem start (h : Structured.At P e (code e)) (regs : Ports m n dst cp up)
    (cnt : m 27 = ↑N) (hn : n.size ≤ w) (hN : N.size ≤ w) :
    ∃ r, Path P 8 (Row.rate w) e m (e+2) r 2 ∧ Ready r (N*n) := by
  let a := m.update 0 (↑(N*n))
  let r := a.update 1 1
  have first : Path P 8 (Row.rate w) e m (e+1) a 1 := by
    refine .one (fetch h 0 (.mul 0 27 19) rfl) rfl ?_ ?_
    · simp [FasterSVP.RAM.Instr.exec, a, regs.cols, cnt]
    · change 11 + (bits (m 27) + 1) * (bits (m 19) + 1) ≤ Row.rate w
      rw [regs.cols, cnt]
      exact (Nat.add_le_add_right (by decide : 11 ≤ 16) _).trans
        (price (x := ↑N) (y := ↑n) hN hn)
  have second : Path P 8 (Row.rate w) (e+1) a (e+2) r 1 := by
    refine .one (fetch h 1 (.const 1 1) rfl) rfl rfl ?_
    change 3 ≤ Row.rate w
    unfold Row.rate
    omega
  exact ⟨r, first.seq second, by constructor <;> simp [r, a, Finsupp.update_apply]⟩

private theorem jump (h : Structured.At P e (code e)) (i j : ℕ)
    (hf : (code e)[i]? = some (.jmpPos 1 (e+j))) (hj : j ≤ 15)
    (one : m 1 = 1) (wt : (e+15).size ≤ w) :
    Path P 8 (Row.rate w) (e+i) m (e+j) m 1 := by
  refine .one (fetch h i _ hf) rfl ?_ ?_
  · simp [FasterSVP.RAM.Instr.exec, one]
  · change 2 + (e+j).size + bits (m 1) ≤ Row.rate w
    rw [one]
    change 2 + (e+j).size + 1 ≤ Row.rate w
    have := (Nat.size_le_size (Nat.add_le_add_left hj e)).trans wt
    unfold Row.rate
    omega

private theorem test (h : Structured.At P e (code e)) (ready : Ready m left)
    (wt : (e + 15).size ≤ w) (wl : left.size ≤ w) :
    Path P 8 (Row.rate w) (e+2) m (if left = 0 then e+3 else e+4) m 1 := by
  refine .one (fetch h 2 (.jmpPos 0 (e+4)) rfl) rfl ?_ ?_
  · simp [FasterSVP.RAM.Instr.exec, ready.count]
    split <;> split <;> omega
  · change 1 + (e+4).size + bits (m 0) ≤ Row.rate w
    rw [ready.count]
    change 1 + (e+4).size + left.size ≤ Row.rate w
    have := (Nat.size_le_size (by omega : e+4 ≤ e+15)).trans wt
    unfold Row.rate
    omega

private theorem load {pc ptr out addr : ℕ} {x : ℤ}
    (fetch : P[pc]? = some (.load out ptr)) (ho : out < 8) (hp : ptr < 8)
    (hptr : m ptr = ↑addr) (hx : m addr = x) (hw : addr.size ≤ w) (hv : bits x ≤ w) :
    Path P 8 (Row.rate w) pc m (pc+1) (m.update out x) 1 := by
  refine .one fetch (by simp [permitted, ho]) ?_ ?_
  · simp [FasterSVP.RAM.Instr.exec, hptr, hx]
  · change 1 + out.size + ptr.size + bits (m ptr) + bits (m (m ptr).toNat) ≤ Row.rate w
    rw [hptr, Int.toNat_natCast, hx]
    change 1 + out.size + ptr.size + addr.size + bits x ≤ Row.rate w
    have : out.size ≤ 3 := Nat.size_le.mpr ho
    have : ptr.size ≤ 3 := Nat.size_le.mpr hp
    unfold Row.rate
    omega

private theorem point (h : Structured.At P e (code e))
    (regs : Ports m n dst cp up) (ready : Ready m (left+1))
    (f : Fits e n dst cp up (left+1) v w) (high : 8 ≤ cp)
    (hx : bits (m (cp + left%n)) ≤ v) :
    ∃ r, Path P 8 (Row.rate w) (e+2) m (e+8) r 5 ∧
      Ready r left ∧ r 4 = m (cp + left%n) := by
  let a := m.update 0 (↑left)
  let b := a.update 2 (↑(left%n))
  let d := b.update 3 (↑cp + ↑(left%n))
  let r := d.update 4 (m (cp + left%n))
  have beginPath : Path P 8 (Row.rate w) (e+2) m (e+4) m 1 :=
    test h ready f.target f.sizeLeft
  have dec : Path P 8 (Row.rate w) (e+4) m (e+5) a 1 := by
    refine .one (fetch h 4 (.sub 0 0 1) rfl) rfl ?_ ?_
    · simp [a, FasterSVP.RAM.Instr.exec, ready.count, ready.unit]
    · change 2 + bits (m 0) + bits (m 1) ≤ Row.rate w
      rw [ready.count, ready.unit]
      change 2 + (left + 1).size + 1 ≤ Row.rate w
      have := f.sizeLeft
      unfold Row.rate
      omega
  have rem : Path P 8 (Row.rate w) (e+5) a (e+6) b 1 := by
    have hx0 : a 0 = ↑left := by simp [a]
    have hx19 := (dec.frame (by decide : 8 ≤ 19)).trans regs.cols
    refine .one (fetch h 5 (.emod 2 0 19) rfl) rfl ?_ ?_
    · simp [b, FasterSVP.RAM.Instr.exec, hx0, hx19, Int.natCast_emod]
    · change 8 + (bits (a 0)+1) * (bits (a 19)+1) ≤ Row.rate w
      rw [hx0, hx19]
      exact (Nat.add_le_add_right (by decide : 8 ≤ 16) _).trans
        (price (x := ↑left) (y := ↑n) f.lower.sizeLeft f.cols)
  have addr : Path P 8 (Row.rate w) (e+6) b (e+7) d 1 :=
    Batch.add_reg (fetch h 6 (.add 3 24 2) rfl) (by decide) (by decide)
      (by decide) (by decide) (((dec.seq rem).frame (by decide : 8 ≤ 24)).trans regs.input)
      (show b 2 = ↑(left%n) by simp [b])
      ((Nat.size_le_size (Nat.le_add_right ..)).trans f.input) f.index
  have head := ((beginPath.seq dec).seq rem).seq addr
  have get : Path P 8 (Row.rate w) (e+7) d (e+8) r 1 :=
    load (fetch h 7 (.load 4 3) rfl) (by decide) (by decide)
      (show d 3 = ↑(cp + left%n) by simp [d]) (head.frame (by omega))
      ((Nat.size_le_size (Nat.add_le_add_left (Nat.mod_le ..) _)).trans f.lower.input)
      (hx.trans (by have := f.values; omega))
  refine ⟨r, head.seq get, ⟨?_, ?_⟩, ?_⟩
  all_goals simp [r, d, b, a, Finsupp.update_apply, ready.unit]

private theorem difference (h : Structured.At P e (code e))
    (regs : Ports m n dst cp up) (ready : Ready m left)
    (f : Fits e n dst cp up left v w) (high : 8 ≤ up)
    (hx : bits (m 4) ≤ v) (hy : bits (m (up + left)) ≤ v) :
    ∃ r, Path P 8 (Row.rate w) (e+8) m (e+13) r 5 ∧
      Ready r left ∧ r 7 = ↑(dst + left) ∧ r 4 = m 4 - 2 * m (up + left) := by
  let y := m (up + left)
  let a := m.update 5 (↑up + ↑left)
  let b := a.update 6 y
  let d := b.update 6 (y+y)
  let u := d.update 4 (m 4 - 2 * y)
  let r := u.update 7 (↑dst + ↑left)
  have hval : v + 2 ≤ w := f.values
  have addr : Path P 8 (Row.rate w) (e+8) m (e+9) a 1 :=
    Batch.add_reg (fetch h 8 (.add 5 25 0) rfl) (by decide) (by decide)
      (by decide) (by decide) regs.moves ready.count
      ((Nat.size_le_size (Nat.le_add_right ..)).trans f.moves) f.sizeLeft
  have get : Path P 8 (Row.rate w) (e+9) a (e+10) b 1 :=
    load (fetch h 9 (.load 6 5) rfl) (by decide) (by decide)
      (show a 5 = ↑(up + left) by simp [a]) (addr.frame (by omega)) f.moves
      (hy.trans (by omega))
  have twice : Path P 8 (Row.rate w) (e+10) b (e+11) d 1 :=
    Batch.add_reg (fetch h 10 (.add 6 6 6) rfl) (by decide) (by decide)
      (by decide) (by decide) (show b 6 = y by simp [b]) (show b 6 = y by simp [b])
      (hy.trans (by omega)) (hy.trans (by omega))
  have sub : Path P 8 (Row.rate w) (e+11) d (e+12) u 1 := by
    have xval : d 4 = m 4 := by simp [d, b, a, Finsupp.update_apply]
    have yval : d 6 = y + y := by simp [d]
    refine .one (fetch h 11 (.sub 4 4 6) rfl) rfl ?_ ?_
    · simp [FasterSVP.RAM.Instr.exec, xval, yval, u, two_mul]
    · change 10 + bits (d 4) + bits (d 6) ≤ Row.rate w
      rw [xval, yval]
      have h2 : bits (y+y) ≤ v+1 := twice_bits hy
      unfold Row.rate
      omega
  have head := ((addr.seq get).seq twice).seq sub
  have out : Path P 8 (Row.rate w) (e+12) u (e+13) r 1 :=
    Batch.add_reg (fetch h 12 (.add 7 22 0) rfl) (by decide) (by decide)
      (by decide) (by decide) ((head.frame (by decide : 8 ≤ 22)).trans regs.dest)
      (show u 0 = ↑left by simp [u, d, b, a, Finsupp.update_apply, ready.count])
      ((Nat.size_le_size (Nat.le_add_right ..)).trans f.dest) f.sizeLeft
  refine ⟨r, head.seq out, ⟨?_, ?_⟩, ?_, ?_⟩
  all_goals simp [r, u, d, b, a, y, Finsupp.update_apply, ready.unit, ready.count]

theorem Ports.keep {r : Memory} (regs : Ports m n dst cp up)
    (same : ∀ i, 8 ≤ i → i < 30 → r i = m i) : Ports r n dst cp up :=
  ⟨(same _ (by decide) (by decide)).trans regs.cols,
   (same _ (by decide) (by decide)).trans regs.dest,
   (same _ (by decide) (by decide)).trans regs.input,
   (same _ (by decide) (by decide)).trans regs.moves⟩

/-- A single pass stores a signed coefficient. All caller headers are
below `dst`. The source vectors can be reused throughout the pass. -/
private theorem slot (h : Structured.At P e (code e))
    (regs : Ports m n dst cp up) (ready : Ready m (left+1))
    (f : Fits e n dst cp up (left+1) v w) (low : 30 ≤ dst)
    (highC : dst + (left+1) ≤ cp) (highU : dst + (left+1) ≤ up)
    (hx : bits (m (cp + left%n)) ≤ v) (hy : bits (m (up + left)) ≤ v) :
    ∃ r, Path P (dst + (left+1)) (Row.rate w) (e+2) m (e+2) r 12 ∧
      Ready r left ∧ (∀ a, 8 ≤ a → a < dst → r a = m a) ∧
      r (dst+left) = m (cp + left%n) - 2 * m (up+left) := by
  obtain ⟨a, p, count, xval⟩ := point h regs ready f (by omega) hx
  have aPorts : Ports a n dst cp up := regs.keep (fun _ hi _ => p.frame hi)
  have keep := p.frame (by omega : 8 ≤ up+left)
  obtain ⟨b, q, cnt, ptr, val⟩ := difference h aPorts count f.lower (by omega)
    (by rw [xval]; exact hx) (by rw [keep]; exact hy)
  rw [xval, keep] at val
  let r := b.update (dst+left) (b 4)
  have store : Path P (dst + (left+1)) (Row.rate w) (e+13) b (e+14) r 1 := by
    refine .store (fetch h 13 (.store 7 4) rfl) ptr (by omega) ?_
    change 7 + bits (b 7) + bits (b 4) ≤ Row.rate w
    rw [ptr, val]
    have hv := value_bits hx hy
    have hw : bits (↑(dst+left : ℕ)) ≤ w := f.lower.dest
    have := f.values
    unfold Row.rate
    omega
  have one : r 1 = 1 := by
    rw [show r = b.update (dst+left) (b 4) from rfl, Finsupp.update_apply,
      ite_eq_right (by omega), cnt.unit]
  have back := jump h 14 2 rfl (by decide) one f.target
  have lo : 8 ≤ dst + (left+1) := by omega
  refine ⟨r, (((p.seq q).widen lo).seq store).seq (back.widen lo), ⟨?_, one⟩, ?_, ?_⟩
  · dsimp only [r]
    rw [Finsupp.update_apply, ite_eq_right (by omega), cnt.count]
  · intro j hj hj'
    dsimp only [r]
    rw [Finsupp.update_apply, ite_eq_right (by omega)]
    exact (p.seq q).frame hj
  · simpa [r] using val

private theorem loop (h : Structured.At P e (code e))
    (regs : Ports m n dst cp up) (ready : Ready m left)
    (f : Fits e n dst cp up left v w) (low : 30 ≤ dst)
    (highC : dst + left ≤ cp) (highU : dst + left ≤ up)
    (bounds : ∀ i < left, bits (m (cp + i%n)) ≤ v ∧ bits (m (up+i)) ≤ v) :
    ∃ r, Path P (dst + left) (Row.rate w) (e+2) m (e+15) r (12*left + 2) ∧
      (∀ j, 8 ≤ j → j < dst → r j = m j) ∧
      (∀ i < left, r (dst+i) = m (cp+i%n) - 2 * m (up+i)) := by
  induction left generalizing m with
  | zero =>
    have t : Path P 8 (Row.rate w) (e+2) m (e+3) m 1 := test h ready f.target f.sizeLeft
    have back := jump h 3 15 rfl (by decide) ready.unit f.target
    exact ⟨m, (t.seq back).widen (by omega), fun _ _ _ => rfl, by simp⟩
  | succ left ih =>
    obtain ⟨hx, hy⟩ := bounds left (Nat.lt_succ_self _)
    obtain ⟨a, p, cnt, keep, saved⟩ := slot h regs ready f low highC highU hx hy
    have aregs := regs.keep (fun j hj hj' => keep j hj (by omega))
    have hw (i : ℕ) (hi : i < left) :
        bits (a (cp+i%n)) ≤ v ∧ bits (a (up+i)) ≤ v := by
      rw [p.frame (by omega : dst + (left + 1) ≤ cp + i%n),
        p.frame (by omega : dst + (left + 1) ≤ up+i)]
      exact bounds i (by omega)
    obtain ⟨r, q, fixed, wrote⟩ := ih aregs cnt f.lower (by omega) (by omega) hw
    refine ⟨r, ?_, fun j hj hj' => (fixed j hj hj').trans (keep j hj hj'), ?_⟩
    · rw [show 12 * (left+1) + 2 = 12 + (12*left+2) by omega]
      exact p.seq (q.widen (by omega))
    · intro i hi
      rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl | hi'
      · exact (q.frame le_rfl).trans saved
      · rw [wrote i hi', p.frame (by omega : dst + (left + 1) ≤ cp + i%n),
          p.frame (by omega : dst + (left + 1) ≤ up+i)]

/-- No destination cells are read. The exact cost in steps is linear in
the number of coefficient cells. Registers 8 through 29 are preserved. -/
theorem generate (h : Structured.At P e (code e))
    (regs : Ports m n dst cp up) (count : m 27 = ↑N) (low : 30 ≤ dst)
    (highC : dst + N*n ≤ cp) (highU : dst + N*n ≤ up)
    (bounds : ∀ i < N*n, bits (m (cp + i%n)) ≤ v ∧ bits (m (up+i)) ≤ v) :
    ∃ r, Path P (dst + N*n) (Row.rate (width e n N dst cp up v))
      e m (e+15) r (steps n N) ∧
      (∀ j, 8 ≤ j → j < dst → r j = m j) ∧
      (∀ i < N*n, r (dst+i) = m (cp+i%n) - 2 * m (up+i)) := by
  let w := width e n N dst cp up v
  have f : Fits e n dst cp up (N*n) v w := by
    constructor <;> unfold w width <;> omega
  obtain ⟨a, startPath, cnt⟩ := start h regs count f.cols (by unfold w width; omega)
  have aregs := regs.keep (fun _ hi _ => startPath.frame hi)
  have hw (i : ℕ) (hi : i < N*n) :
      bits (a (cp+i%n)) ≤ v ∧ bits (a (up+i)) ≤ v := by
    rw [startPath.frame (by omega : 8 ≤ cp+i%n), startPath.frame (by omega : 8 ≤ up+i)]
    exact bounds i hi
  obtain ⟨r, p, keep, saved⟩ := loop h aregs cnt f low highC highU hw
  refine ⟨r, ?_, fun j hj hj' => (keep j hj hj').trans (startPath.frame hj), ?_⟩
  · rw [steps, show 12 * (N*n) + 4 = 2 + (12 * (N*n) + 2) by omega]
    exact (startPath.widen (by omega)).seq p
  · intro i hi
    rw [saved i hi, startPath.frame (by omega : 8 ≤ cp+i%n),
      startPath.frame (by omega : 8 ≤ up+i)]

end CVP.ResidentGenerate
