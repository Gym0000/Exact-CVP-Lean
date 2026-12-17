module

public import CVP.ResidentRestore

/-!
# Commit the selected correction while preserving the fixed move table

The source address comes from the actual register 3, the column count and
the restored candidate pointer. Each coordinate is loaded from that row
and stored into the current point. There is no public-output serialization.
-/

@[expose] public section
namespace CVP.ResidentCommit

open LinftySVP.Algorithm CVPBase.RAM CVPBase.Distance CVPBase.Selection

def code (e : ℕ) : Program := [
  .const 1 1, .const 7 0, .add 0 19 7, .mul 4 3 19, .add 4 4 22,
  .jmpPos 0 (e+7), .jmpPos 1 (e+13), .sub 0 0 1, .add 5 4 0,
  .load 5 5, .add 6 24 0, .store 6 5, .jmpPos 1 (e+5)]

@[simp] theorem length_code (e : ℕ) : (code e).length = 13 := rfl

def steps (n : ℕ) := 7*n + 7

def width (e cp n v : ℕ) := (e+13).size + (cp+n).size + v + 1

def Saved (m r : Memory) (cp : ℕ) : Prop :=
  ∀ j, j < cp → (j = 2 ∨ j = 3 ∨ 8 ≤ j) → r j = m j

structure Ready (m : Memory) (src cp left : ℕ) : Prop where
  count : m 0 = ↑left
  unit : m 1 = 1
  fromAddr : m 4 = ↑src
  current : m 24 = ↑cp

variable {P : Program} {e n dst src cp idx left w : ℕ} {m : Memory}

private theorem fetch (h : Structured.At P e (code e)) (i : ℕ) (op : Instr)
    (hi : (code e)[i]? = some op) : P[e + i]? = some op :=
  (h _ (List.getElem?_eq_some_iff.mp hi).choose).trans hi

private theorem setup (place : Structured.At P e (code e))
    (ix : m 3 = ↑idx) (cols : m 19 = ↑n) (dest : m 22 = ↑dst)
    (cur : m 24 = ↑cp) (hi : idx ≤ cp) (endRow : dst + idx*n + n ≤ cp)
    (hw : (cp+n).size ≤ w) :
    ∃ r, Path P 8 (Row.rate w) e m (e+5) r 5 ∧
      Ready r (dst + idx*n) cp n ∧ Saved m r cp := by
  let a := m.update 1 1
  let b := a.update 7 0
  let d := b.update 0 (↑n+0)
  let f := d.update 4 (↑(idx*n))
  let r := f.update 4 ((↑(idx*n) : ℤ) + dst)
  have p : Path P 8 (Row.rate w) e m (e+1) a 1 := by
    refine .one (fetch place 0 (.const 1 1) rfl) rfl rfl ?_
    change 3 ≤ Row.rate w
    unfold Row.rate; omega
  have q : Path P 8 (Row.rate w) (e+1) a (e+2) b 1 := by
    refine .one (fetch place 1 (.const 7 0) rfl) rfl rfl ?_
    change 4 ≤ Row.rate w
    unfold Row.rate; omega
  have wn := (Nat.size_le_size (Nat.le_add_left n cp)).trans hw
  have cnt : Path P 8 (Row.rate w) (e+2) b (e+3) d 1 :=
    Batch.add_reg (fetch place 2 (.add 0 19 7) rfl) (by decide) (by decide)
      (by decide) (by decide) (((p.seq q).frame (by decide : 8 ≤ 19)).trans cols)
      (show b 7 = 0 by simp [b]) wn (show bits 0 ≤ w from Nat.zero_le _)
  have ix' : d 3 = ↑idx := by simp [d, b, a, Finsupp.update_apply, ix]
  have len := (((p.seq q).seq cnt).frame (by decide : 8 ≤ 19)).trans cols
  have off : Path P 8 (Row.rate w) (e+3) d (e+4) f 1 := by
    refine .one (fetch place 3 (.mul 4 3 19) rfl) rfl ?_ ?_
    · simp [FasterSVP.RAM.Instr.exec, f, ix', len]
    · change 11 + (bits (d 3)+1) * (bits (d 19)+1) ≤ Row.rate w
      rw [ix', len]
      change 11 + (idx.size + 1)*(n.size + 1) ≤ Row.rate w
      have wi := (Nat.size_le_size (hi.trans (Nat.le_add_right ..))).trans hw
      have h := Nat.mul_le_mul (Nat.add_le_add_right wi 1) (Nat.add_le_add_right wn 1)
      unfold Row.rate
      rw [sq]
      omega
  have body := ((p.seq q).seq cnt).seq off
  have addr : Path P 8 (Row.rate w) (e+4) f (e+5) r 1 :=
    Batch.add_reg (fetch place 4 (.add 4 4 22) rfl) (by decide) (by decide)
      (by decide) (by decide) (show f 4 = ↑(idx*n) by simp [f])
      ((body.frame (by decide : 8 ≤ 22)).trans dest)
      ((Nat.size_le_size (by omega : idx*n ≤ cp+n)).trans hw)
      ((Nat.size_le_size (by omega : dst ≤ cp+n)).trans hw)
  have full := body.seq addr
  refine ⟨r, full, ⟨?_, ?_, ?_, (full.frame (by decide : 8 ≤ 24)).trans cur⟩, ?_⟩
  · simp [r, f, d, Finsupp.update_apply]
  · simp [r, f, d, b, a, Finsupp.update_apply]
  · simp [r, add_comm]
  · rintro j _ (rfl | rfl | hj)
    · simp [r, f, d, b, a, Finsupp.update_apply]
    · simp [r, f, d, b, a, Finsupp.update_apply]
    · exact full.frame hj

private theorem jump (h : Structured.At P e (code e)) (i j : ℕ)
    (hf : (code e)[i]? = some (.jmpPos 1 (e+j))) (hj : j ≤ 13)
    (one : m 1 = 1) (wt : (e+13).size ≤ w) :
    Path P 8 (Row.rate w) (e+i) m (e+j) m 1 := by
  refine .one (fetch h i _ hf) rfl ?_ ?_
  · simp [FasterSVP.RAM.Instr.exec, one]
  · change 2 + (e+j).size + bits (m 1) ≤ Row.rate w
    rw [one]
    change 2 + (e+j).size + 1 ≤ Row.rate w
    have := (Nat.size_le_size (Nat.add_le_add_left hj e)).trans wt
    unfold Row.rate
    omega

private theorem test (h : Structured.At P e (code e)) (ready : Ready m src cp left)
    (wt : (e + 13).size ≤ w) (wl : left.size ≤ w) :
    Path P 8 (Row.rate w) (e+5) m (if left = 0 then e+6 else e+7) m 1 := by
  refine .one (fetch h 5 (.jmpPos 0 (e+7)) rfl) rfl ?_ ?_
  · simp [FasterSVP.RAM.Instr.exec, ready.count]
    split <;> split <;> omega
  · change 1 + (e+7).size + bits (m 0) ≤ Row.rate w
    rw [ready.count]
    change 1 + (e+7).size + left.size ≤ Row.rate w
    have := (Nat.size_le_size (by omega : e+7 ≤ e+13)).trans wt
    unfold Row.rate
    omega

private theorem slot (h : Structured.At P e (code e)) (ready : Ready m src cp (left+1))
    (low : 30 ≤ src) (sep : src+(left+1) ≤ cp) (wt : (e+13).size ≤ w)
    (hw : (cp+(left+1)).size ≤ w) (hv : bits (m (src+left)) ≤ w) :
    ∃ r, Path P (cp+(left+1)) (Row.rate w) (e+5) m (e+5) r 7 ∧
      Ready r src cp left ∧ Saved m r cp ∧ r (cp+left) = m (src+left) := by
  let a := m.update 0 (↑left)
  let b := a.update 5 ((src:ℤ)+left)
  let d := b.update 5 (m (src+left))
  let u := d.update 6 ((cp:ℤ)+left)
  let r := u.update (cp+left) (u 5)
  have small (i : ℕ) (hi : i ≤ cp+(left+1)) : i.size ≤ w :=
    (Nat.size_le_size hi).trans hw
  have enter : Path P 8 (Row.rate w) (e+5) m (e+7) m 1 := test h ready wt (small _ (by omega))
  have dec : Path P 8 (Row.rate w) (e+7) m (e+8) a 1 := by
    refine .one (fetch h 7 (.sub 0 0 1) rfl) rfl ?_ ?_
    · simp [a, FasterSVP.RAM.Instr.exec, ready.count, ready.unit]
    · change 2 + bits (m 0) + bits (m 1) ≤ Row.rate w
      rw [ready.count, ready.unit]
      change 2 + (left+1).size + 1 ≤ Row.rate w
      have := small (left+1) (by omega)
      unfold Row.rate
      omega
  have addr : Path P 8 (Row.rate w) (e+8) a (e+9) b 1 :=
    Batch.add_reg (fetch h 8 (.add 5 4 0) rfl) (by decide) (by decide)
      (by decide) (by decide) (show a 4 = ↑src by simp [a, Finsupp.update_apply, ready.fromAddr])
      (show a 0 = ↑left by simp [a]) (small _ (by omega)) (small _ (by omega))
  have head := (enter.seq dec).seq addr
  have get : Path P 8 (Row.rate w) (e+9) b (e+10) d 1 := by
    have ptr : b 5 = ↑(src+left) := by simp [b]
    refine .one (fetch h 9 (.load 5 5) rfl) rfl ?_ ?_
    · simp only [FasterSVP.RAM.Instr.exec, ptr, Int.toNat_natCast,
        head.frame (by omega : 8 ≤ src+left), d]
    · change 7 + bits (b 5) + bits (b (b 5).toNat) ≤ Row.rate w
      rw [ptr, Int.toNat_natCast, head.frame (by omega)]
      change 7 + (src+left).size + bits (m (src+left)) ≤ Row.rate w
      have := small (src+left) (by omega)
      unfold Row.rate
      omega
  have put : Path P 8 (Row.rate w) (e+10) d (e+11) u 1 :=
    Batch.add_reg (fetch h 10 (.add 6 24 0) rfl) (by decide) (by decide)
      (by decide) (by decide) (((head.seq get).frame (by decide : 8 ≤ 24)).trans ready.current)
      (show d 0 = ↑left by simp [d, b, a, Finsupp.update_apply]) (small _ (by omega))
      (small _ (by omega))
  have body := (head.seq get).seq put
  have u5 : u 5 = m (src+left) := by simp [u, d, Finsupp.update_apply]
  have u6 : u 6 = ↑(cp+left) := by simp [u]
  have store : Path P (cp+(left+1)) (Row.rate w) (e+11) u (e+12) r 1 := by
    refine .store (fetch h 11 (.store 6 5) rfl) u6 (by omega) ?_
    change 7 + bits (u 6) + bits (u 5) ≤ Row.rate w
    rw [u5, u6]
    change 7 + (cp+left).size + bits (m (src+left)) ≤ Row.rate w
    have := small (cp+left) (by omega)
    unfold Row.rate
    omega
  have same (i : ℕ) (hi : i < cp) : r i = u i := by
    dsimp only [r]
    rw [Finsupp.update_apply, ite_eq_right (by omega)]
  have unit : r 1 = 1 := by
    rw [same _ (by omega)]
    simp [u, d, b, a, Finsupp.update_apply, ready.unit]
  have back := jump h 12 5 rfl (by decide) unit wt
  have room : 8 ≤ cp+(left+1) := by omega
  refine ⟨r, ((body.widen room).seq store).seq (back.widen room),
    ⟨?_, unit, ?_, ?_⟩, ?_, ?_⟩
  · rw [same _ (by omega)]
    simp [u, d, b, a, Finsupp.update_apply]
  · rw [same _ (by omega)]
    simp [u, d, b, a, Finsupp.update_apply, ready.fromAddr]
  · rw [same _ (by omega), body.frame (by decide), ready.current]
  · intro j hj hj'
    rw [same j hj]
    rcases hj' with (rfl | rfl | h8)
    · simp [u, d, b, a, Finsupp.update_apply]
    · simp [u, d, b, a, Finsupp.update_apply]
    · exact body.frame h8
  · simpa [r] using u5

private theorem loop (place : Structured.At P e (code e)) (ready : Ready m src cp left)
    (low : 30 ≤ src) (sep : src+left ≤ cp) (wt : (e+13).size ≤ w)
    (hw : (cp+left).size ≤ w) (hv : ∀ i < left, bits (m (src+i)) ≤ w) :
    ∃ r, Path P (cp+left) (Row.rate w) (e+5) m (e+13) r (7*left+2) ∧
      Saved m r cp ∧ ∀ i < left, r (cp+i) = m (src+i) := by
  induction left generalizing m with
  | zero =>
    have p : Path P 8 (Row.rate w) (e+5) m (e+6) m 1 :=
      test place ready wt (by simp)
    have q := jump place 6 13 rfl (by decide) ready.unit wt
    exact ⟨m, (p.seq q).widen (by omega), fun _ _ _ => rfl, by simp⟩
  | succ left ih =>
    obtain ⟨a, p, next, keep, wrote⟩ := slot place ready low sep wt hw
      (hv _ (Nat.lt_succ_self _))
    have val (i : ℕ) (hi : i < left) : a (src+i) = m (src+i) :=
      keep _ (by omega) (.inr (.inr (by omega)))
    obtain ⟨r, q, safe, copy⟩ := ih next (by omega)
      ((Nat.size_le_size (by omega : cp+left ≤ cp+(left+1))).trans hw)
      (fun i hi => by rw [val i hi]; exact hv i (by omega))
    refine ⟨r, ?_, fun j hj hj' => (safe j hj hj').trans (keep j hj hj'), ?_⟩
    · rw [show 7*left.succ+2 = 7+(7*left+2) by omega]
      exact p.seq (q.widen (by omega))
    · intro i hi
      rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl | hi'
      · exact (q.frame le_rfl).trans wrote
      · exact (copy i hi').trans (val i hi')

/-- Commit all coordinates of the actual selected occurrence, using a
single loop independent of the input dimension. -/
theorem commit {v : ℕ} (place : Structured.At P e (code e))
    (ix : m 3 = ↑idx) (cols : m 19 = ↑n) (dest : m 22 = ↑dst)
    (cur : m 24 = ↑cp) (low : 30 ≤ dst) (hi : idx ≤ cp) (endRow : dst + idx*n + n ≤ cp)
    (hv : ∀ j : Fin n, bits (m (dst + idx*n + j.val)) ≤ v) :
    ∃ r, Path P (cp+n) (Row.rate (width e cp n v)) e m (e+13) r (steps n) ∧
      Saved m r cp ∧ ∀ j : Fin n, r (cp+j.val) = m (dst+idx*n+j.val) := by
  let w := width e cp n v
  have hw : (cp+n).size ≤ w := by unfold w width; omega
  have wt : (e+13).size ≤ w := by unfold w width; omega
  obtain ⟨a, p, ready, keep⟩ := setup place ix cols dest cur hi endRow hw
  have bounds (i : ℕ) (hi : i < n) : bits (a (dst+idx*n+i)) ≤ w := by
    rw [p.frame (by omega)]
    exact (hv ⟨i,hi⟩).trans (by unfold w width; omega)
  obtain ⟨r, q, safe, wrote⟩ := loop place ready (by omega) endRow wt hw bounds
  refine ⟨r, ?_, fun j hj hj' => (safe j hj hj').trans (keep j hj hj'), ?_⟩
  · rw [steps, show 7*n+7 = 5+(7*n+2) by omega]
    exact (p.widen (by omega)).seq q
  · intro j
    rw [wrote j.val j.isLt, p.frame (by omega)]

end CVP.ResidentCommit
