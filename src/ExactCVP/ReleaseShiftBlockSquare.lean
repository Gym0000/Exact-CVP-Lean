import ExactCVP.ReleaseShiftBlockCell

/-! # Full second pass and composition with the first pass -/

namespace CVPRelease.ShiftBlock

open CVP.Checks.AVW CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {W : Window} {m u : Memory} {p q N w d a j : ℕ} {A : HighBits.Edge N}

theorem paintInit_run (l : Pair W p q N) (h : Params p q A d m) (least : m 34 = edgeMin A)
    (peak : m 35 = (a : ℤ)) :
    Checked W (block paintInit) m 2 (paintWrites q N) (fun u =>
      Encoder p q A d u ∧ u 20 = ((N*N : ℕ) : ℤ) ∧ u 35 = (a : ℤ)) := by
  have room := l.src.room
  have wn : addressBits N ≤ (W.env 0).width := address_word l.src.side
  have ws : bits ((N : ℤ)*N) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word l.src.count
  have r : Checked W (block paintInit) m 2 {20,33} (fun u =>
      u 20 = ((N*N : ℕ) : ℤ) ∧ u 33 = ((N^3 : ℕ) : ℤ)) := by
    refine Checked.block paintInit ?_ ?_ ?_
    · simp [paintInit, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
        memoryAddresses, Finsupp.update_apply, h.src.dim, wn, ws]
      omega
    · simp [paintInit, writesIn, Named.Op.lower, Op.writeAddress]
    · simp [paintInit, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
        h.src.dim, pow_succ]
  have sub : ({20,33} : Finset ℕ) ⊆ paintWrites q N := by
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rw [mem_paintWrites]
    omega
  exact r.mono sub le_rfl fun _ fr v =>
    ⟨⟨h.paint l (frame_mono fr sub), v.2, (fr 34 (by decide)).trans least⟩,
      v.1, (fr 35 (by decide)).trans peak⟩

/-- A suffix is correct in physical memory. The running maximum is
characterized by its upper bounds, including the incoming maximum. -/
structure Painted (p q : ℕ) (A : HighBits.Edge N) (d w a j : ℕ) (m : Memory) : Prop where
  enc : Encoder p q A d m
  count : m 20 = (j : ℤ)
  cells : ∀ k : Fin (N*N), j ≤ k.val →
    m (q+k.val) = (digit A d k.divNat k.modNat : ℤ)
  peak : ∃ b : ℕ, m 35 = (b : ℤ) ∧ b.size ≤ edgeWidth w N ∧
    ∀ t, b ≤ t ↔ a ≤ t ∧ ∀ k : Fin (N*N), j ≤ k.val → digit A d k.divNat k.modNat ≤ t

theorem Painted.control (h : Painted p q A d w a j m) (l : Pair W p q N) :
    Painted p q A d w a j (m.update ctl 1) := by
  have fr := (SameOutside.refl Edge.controlWrites m).update
    (show ctl ∈ Edge.controlWrites by decide) (1 : ℤ)
  refine ⟨h.enc.scratch l.src fr, ?_, ?_, ?_⟩
  · simpa [Finsupp.update_apply, show ctl = 256 from rfl] using h.count
  · intro k hk
    exact (fr _ (by rw [Edge.mem_controlWrites]; have := (l.dst.slot k).1; omega)).trans
      (h.cells k hk)
  · simpa [Finsupp.update_apply, show ctl = 256 from rfl] using h.peak

theorem max_size {b c s : ℕ} (hb : b.size ≤ s) (hc : c.size ≤ s) :
    (max b c).size ≤ s := by
  rcases max_choice b c with e|e
  · rwa [e]
  · rwa [e]

theorem paint_round (k : Fin (N*N)) (l : Pair W p q N) (h : Painted p q A d w a (k.val+1) m)
    (fits : Edge.FitsTable w A) (hd : d ≤ N*N) (wide : edgeWidth w N + 1 ≤ (W.env 0).width) :
    Checked W cellText m cellTicks (paintWrites q N) (Painted p q A d w a k.val) := by
  obtain ⟨b,peak,wb,spec⟩ := h.peak
  have step := cell_run k l h.enc h.count peak fits hd wb wide
  apply step.mono (cell_sub q k) le_rfl
  rintro u fr ⟨count,store,high⟩
  have lo := (l.dst.slot k).1
  have keep (r : ℕ) (ne : r ≠ q+k.val) (ne' : r ≠ 35) (hr : 30 ≤ r) (hc : r ≠ 256) :
      u r = m r := by
    apply fr
    simp only [cellWrites, Finset.mem_insert, Edge.mem_controlWrites]
    omega
  refine ⟨⟨h.enc.toParams.paint l (frame_mono fr (cell_sub q k)),
      (keep 33 (by omega) (by decide) (by decide) (by decide)).trans h.enc.cube,
      (keep 34 (by omega) (by decide) (by decide) (by decide)).trans h.enc.least⟩,
    count, ?_, ⟨_,high,max_size wb (digit_bits fits hd _ _),?_⟩⟩
  · intro f hf
    rcases hf.eq_or_lt with e|e
    · exact Fin.ext e ▸ store
    · exact (keep _ (by omega) (by omega) (by omega) (by omega)).trans (h.cells f e)
  · intro t
    rw [max_le_iff, spec]
    constructor
    · rintro ⟨⟨old, tail⟩, cur⟩
      refine ⟨old, fun f hf => ?_⟩
      rcases hf.eq_or_lt with e|e
      · exact Fin.ext e ▸ cur
      · exact tail f e
    · exact fun e => ⟨⟨e.1, fun f hf => e.2 f (by omega)⟩, e.2 k le_rfl⟩

def paintTicks (N : ℕ) : ℕ := 2 + (N*N * (cellTicks+3) + 3)

structure Written (q : ℕ) (A : HighBits.Edge N) (d w a : ℕ) (m : Memory) : Prop where
  table : Edge.TableAt m q (fun i j => (digit A d i j : ℤ))
  peak : ∃ b : ℕ, m 35 = (b : ℤ) ∧ b.size ≤ edgeWidth w N ∧
    ∀ t, b ≤ t ↔ a ≤ t ∧ ∀ i j, digit A d i j ≤ t

theorem paint_run (l : Pair W p q N) (h : Params p q A d m) (least : m 34 = edgeMin A)
    (peak : m 35 = (a : ℤ)) (wa : a.size ≤ edgeWidth w N)
    (fits : Edge.FitsTable w A) (hd : d ≤ N*N) (wide : edgeWidth w N + 1 ≤ (W.env 0).width) :
    Checked W paintText m (paintTicks N) (paintWrites q N) (Written q A d w a) := by
  refine (paintInit_run l h least peak).seq_same ?_
  rintro s _ ⟨enc,c,high⟩
  have start : Painted p q A d w a (N*N) s := by
    refine ⟨enc,c,fun k hk => False.elim (k.isLt.not_ge hk),a,high,wa,?_⟩
    exact fun _ => ⟨fun e => ⟨e, fun k hk => False.elim (k.isLt.not_ge hk)⟩, And.left⟩
  have ctrl : ctl ∈ paintWrites q N := by rw [mem_paintWrites]; exact .inr (.inr (.inl (.inr rfl)))
  have loop : Checked W (.whilePos r[20] cellText) s (N*N * (cellTicks+3) + 3) (paintWrites q N)
      (Painted p q A d w a 0) :=
    Checked.countdown (I := Painted p q A d w a) l.src.room ctrl l.src.count start
      (fun _ _ v => v.count) (fun _ _ v => v.control l)
      (fun j _ hj v => paint_round ⟨j,hj⟩ l v fits hd wide)
  apply loop.result
  intro t _ v
  obtain ⟨b,out,wb,spec⟩ := v.peak
  refine ⟨Edge.tableAt_iff_flat.mpr (fun k => v.cells k (Nat.zero_le _)), b,out,wb,?_⟩
  intro r
  rw [spec]
  simp only [Nat.zero_le, forall_const]
  exact and_congr_right fun _ => flat_iff (f := digit A d) (P := fun z => z ≤ r)

def squareText : Text := .seq scanText paintText
def squareTicks (N : ℕ) : ℕ := scanTicks N + paintTicks N
def squareWrites (q N : ℕ) : Finset ℕ := scanWrites ∪ paintWrites q N

theorem mem_squareWrites {r : ℕ} : r ∈ squareWrites q N ↔
    (20 ≤ r ∧ r < 30) ∨ (33 ≤ r ∧ r ≤ 35) ∨ r = 256 ∨ (q ≤ r ∧ r < q + N*N) := by
  rw [squareWrites, Finset.mem_union, mem_scanWrites, mem_paintWrites]
  omega

theorem square_run (pos : 0 < N) (l : Pair W p q N) (h : Params p q A d m)
    (peak : m 35 = (a : ℤ)) (wa : a.size ≤ edgeWidth w N)
    (fits : Edge.FitsTable w A) (hd : d ≤ N*N) (wide : edgeWidth w N + 1 ≤ (W.env 0).width) :
    Checked W squareText m (squareTicks N) (squareWrites q N) (Written q A d w a) :=
  (scan_run pos l.src h.src fits (by unfold edgeWidth at wide; omega)).seq fun _ fr v =>
    paint_run l (h.scan l.src fr) v ((fr 35 (by rw [mem_scanWrites]; omega)).trans peak)
      wa fits hd wide

theorem square_rate (N : ℕ) : squareTicks N = 39 * (N*N) + 10 := by
  unfold squareTicks scanTicks paintTicks cellTicks
  omega

#print axioms squareText
#print axioms square_run

end CVPRelease.ShiftBlock
