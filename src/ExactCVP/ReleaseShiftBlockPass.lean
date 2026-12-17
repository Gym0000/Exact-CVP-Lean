import ExactCVP.ReleaseShiftBlockSquare

/-! # Walking the three adjacent source and destination squares -/

namespace CVPRelease.ShiftBlock

open CVP.Checks.AVW CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {W : Window} {m u : Memory} {p q N w d a : ℕ} {A : HighBits.Edge N}

def scratch : Finset ℕ := rg 20 16 ∪ {256}
def passWrites (q N : ℕ) : Finset ℕ := scratch ∪ rg q (N*N)

theorem mem_scratch {r : ℕ} : r ∈ scratch ↔ (20 ≤ r ∧ r < 36) ∨ r = 256 := by
  rw [scratch, Finset.mem_union, mem_rg, Finset.mem_singleton]

theorem mem_passWrites {r : ℕ} :
    r ∈ passWrites q N ↔ ((20 ≤ r ∧ r < 36) ∨ r = 256) ∨ q ≤ r ∧ r < q+N*N := by
  rw [passWrites, Finset.mem_union, mem_scratch, mem_rg]

theorem square_sub (q N : ℕ) : squareWrites q N ⊆ passWrites q N := by
  intro r hr
  rw [mem_squareWrites] at hr
  rw [mem_passWrites]
  omega

theorem keep_low (high : 256 < p) (fr : SameOutside scratch m u)
    (h : Edge.TableAt m p A) : Edge.TableAt u p A := by
  intro i j
  exact (fr _ (by rw [mem_scratch]; omega)).trans (h i j)

theorem keep_pass (high : 256 < p) (sep : Disjoint (rg p (N*N)) (rg q (N*N)))
    (fr : SameOutside (passWrites q N) m u) (h : Edge.TableAt m p A) : Edge.TableAt u p A := by
  intro i j
  have free := Finset.disjoint_left.mp sep (Edge.row_mem p i j)
  rw [mem_rg] at free
  exact (fr _ (by rw [mem_passWrites]; omega)).trans (h i j)

structure Cursor (p q N d : ℕ) (m : Memory) : Prop where
  dim : m 210 = (N : ℤ)
  src : m 30 = (p : ℤ)
  dst : m 31 = (q : ℤ)
  factor : m 32 = (d : ℤ)

theorem Cursor.params (h : Cursor p q N d m) (tab : Edge.TableAt m p A) : Params p q A d m :=
  ⟨⟨h.dim, h.src, tab⟩, h.dst, h.factor⟩

theorem Cursor.keep (h : Cursor p q N d m) (lo : 256 < q)
    (fr : SameOutside (squareWrites q N) m u) : Cursor p q N d u :=
  ⟨(fr 210 (by rw [mem_squareWrites]; omega)).trans h.dim,
    (fr 30 (by rw [mem_squareWrites]; omega)).trans h.src,
    (fr 31 (by rw [mem_squareWrites]; omega)).trans h.dst,
    (fr 32 (by rw [mem_squareWrites]; omega)).trans h.factor⟩

def startOps : Ops :=
  [.const r[35] 0, .add r[30] r[254] r[35], .add r[31] r[212] r[35],
   .mul r[32] r[210] r[210]]

def advanceOps : Ops :=
  [.mul r[20] r[210] r[210], .add r[30] r[30] r[20], .add r[31] r[31] r[20],
   .ediv r[32] r[32] r[210]]

theorem start_run (l : Pair W p q N) (dim : m 210 = (N : ℤ))
    (src : m 254 = (p : ℤ)) (dst : m 212 = (q : ℤ)) :
    Checked W (block startOps) m 4 scratch (fun u => Cursor p q N (N*N) u ∧ u 35 = 0) := by
  have room := l.src.room
  have wp : addressBits p ≤ (W.env 0).width := address_word ((Nat.le_add_right ..).trans l.src.bound)
  have wq : addressBits q ≤ (W.env 0).width := address_word ((Nat.le_add_right ..).trans l.dst.bound)
  have wn : addressBits N ≤ (W.env 0).width := address_word l.src.side
  have zero : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  refine Checked.block startOps ?_ ?_ ?_
  · simp [startOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, dim, src, dst, wp, wq, wn, zero]
    omega
  · simp [startOps, writesIn, Named.Op.lower, Op.writeAddress, mem_scratch]
  · refine ⟨⟨?_,?_,?_,?_⟩,?_⟩ <;>
      simp [startOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, dim, src, dst]

theorem advance_run (l : Pair W p q N) (h : Cursor p q N d m) (hd : d ≤ N*N) :
    Checked W (block advanceOps) m 4 {20,30,31,32} (Cursor (p+N*N) (q+N*N) N (d/N)) := by
  have room := l.src.room
  have wp : addressBits p ≤ (W.env 0).width := address_word ((Nat.le_add_right ..).trans l.src.bound)
  have wq : addressBits q ≤ (W.env 0).width := address_word ((Nat.le_add_right ..).trans l.dst.bound)
  have wn : addressBits N ≤ (W.env 0).width := address_word l.src.side
  have wd : addressBits d ≤ (W.env 0).width := address_word (hd.trans l.src.count)
  have ws : bits ((N : ℤ)*N) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word l.src.count
  refine Checked.block advanceOps ?_ ?_ ?_
  · simp [advanceOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, h.dim, h.src, h.dst, h.factor, wp, wq, wn, wd, ws]
    omega
  · simp [advanceOps, writesIn, Named.Op.lower, Op.writeAddress]
  · constructor <;> simp [advanceOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      h.dim, h.src, h.dst, h.factor]

def passText : Text := .seq squareText (block advanceOps)
def passTicks (N : ℕ) : ℕ := squareTicks N + 4

theorem pass_run (pos : 0 < N) (l : Pair W p q N) (h : Cursor p q N d m)
    (tab : Edge.TableAt m p A) (peak : m 35 = (a : ℤ)) (wa : a.size ≤ edgeWidth w N)
    (fits : Edge.FitsTable w A) (hd : d ≤ N*N) (wide : edgeWidth w N + 1 ≤ (W.env 0).width) :
    Checked W passText m (passTicks N) (passWrites q N)
      (fun u => Written q A d w a u ∧ Cursor (p+N*N) (q+N*N) N (d/N) u) := by
  have square := square_run pos l (h.params tab) peak wa fits hd wide
  have r : Checked W squareText m (squareTicks N) (passWrites q N)
      (fun s => Written q A d w a s ∧ Cursor p q N d s) :=
    square.mono (square_sub q N) le_rfl fun _ fr v => ⟨v,h.keep l.dst.high fr⟩
  refine r.seq_same (j := 4) ?_
  rintro s _ ⟨v,c⟩
  have sub : ({20,30,31,32} : Finset ℕ) ⊆ scratch := by decide
  apply (advance_run l c hd).mono (sub.trans Finset.subset_union_left) le_rfl
  intro t fr next
  obtain ⟨b,out,wb,spec⟩ := v.peak
  exact ⟨⟨keep_low l.dst.high (frame_mono fr sub) v.table,
    b,(fr 35 (by decide)).trans out,wb,spec⟩,next⟩

#print axioms passText
#print axioms pass_run

end CVPRelease.ShiftBlock
