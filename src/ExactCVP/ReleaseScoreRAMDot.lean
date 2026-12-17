import ExactCVP.ReleaseScoreRAMCode

/-! # Signed dot products with a trace of both loads at each coordinate -/

namespace CVPRelease.ScoreRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog loopLog_length)

open Edge (RowLayout EdgeInput Live edgeWrites mem_edgeWrites)
open Chunks (blockLog indirect)

variable {W : Window} {s : Memory} {p r n w : ℕ} {x z : Fin n → ℤ}

def termLog (p r : ℕ) (x z : Fin n → ℤ) (j : Fin n) : Log :=
  [none, none, none, some (.read (p+j.val) (x j)), some (.read (r+j.val) (z j)), none, none]

def dotLog (p r : ℕ) (x z : Fin n → ℤ) : Log :=
  [none,none,none] ++ loopLog (termLog p r x z) n le_rfl

theorem dotLog_length (p r : ℕ) (x z : Fin n → ℤ) : (dotLog p r x z).length = dotTicks n := by
  rw [dotLog, List.length_append, loopLog_length (ticks := 7) (fun _ => rfl)]
  rfl

structure DotInv (p r : ℕ) (x z : Fin n → ℤ) (k : ℕ) (s : Memory) : Prop where
  input : EdgeInput p r x z s
  live : Live s k (tailSum (fun j => x j * z j) k)

theorem DotInv.control {k : ℕ} (h : DotInv p r x z k s) (lay : RowLayout W p r n) :
    DotInv p r x z k (s.update ctl 1) := by
  have ctrl : ctl ∈ edgeWrites := mem_edgeWrites.mpr (.inr rfl)
  refine ⟨h.input.keep lay ((SameOutside.refl edgeWrites s).update ctrl 1), ?_⟩
  have eq : ctl = 256 := rfl
  constructor <;> simp [eq, Finsupp.update_apply, h.live.one, h.live.count, h.live.acc]

theorem loads_observed (j : Fin n) (lay : RowLayout W p r n) (h : DotInv p r x z (j.val+1) s) :
    Observed (block Edge.loadOps) s
      [none,none,none,some (.read (p+j.val) (x j)),some (.read (r+j.val) (z j))] := by
  apply Observed.ops _ (by simp [Edge.loadOps, Named.Op.lower])
  obtain ⟨⟨lp, _⟩, ⟨lr, _⟩⟩ := lay.addresses j
  have ep : ((p : ℤ) + j.val).toNat = p + j.val := by omega
  have er : ((r : ℤ) + j.val).toNat = r + j.val := by omega
  have p21 : p + j.val ≠ 21 := by omega
  have p23 : p + j.val ≠ 23 := by omega
  have p24 : p + j.val ≠ 24 := by omega
  have r21 : r + j.val ≠ 21 := by omega
  have r23 : r + j.val ≠ 23 := by omega
  have r24 : r + j.val ≠ 24 := by omega
  simp [Edge.loadOps, blockLog, Named.Op.lower, Op.instruction, Op.eval, indirect,
    Finsupp.update_apply, h.live.one, h.live.count, h.input.left, h.input.right, ep, er,
    p21, p23, p24, r21, r23, r24, h.input.xs j, h.input.ys j]

theorem mac_exact {a b c : ℤ} {k : ℕ} (room : 256 < W.hi)
    (live : Live s k c) (left : s 23 = a) (right : s 24 = b)
    (ha : bits a ≤ w) (hb : bits b ≤ w) (hc : bits c ≤ (W.env 0).width)
    (wide : 2*w ≤ (W.env 0).width) :
    ∃ y, Traced W (block macOps) s y 2 edgeWrites [none,none] ∧ Live y k (a*b+c) := by
  have prod := bits_mul_bound a b
  have safe : safeBlock W macOps s := by
    simp [macOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, live.acc, left, right, hc]
    omega
  have writes : writesIn edgeWrites macOps s := by
    simp [macOps, writesIn, Named.Op.lower, Op.writeAddress, mem_edgeWrites]
  refine ⟨_, ⟨ExactRun.ofBlock macOps safe writes, rfl,
    Observed.ops _ (by simp [macOps, Named.Op.lower]) rfl⟩, ?_⟩
  constructor <;> simp [macOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
    live.one, live.count, live.acc, left, right]

theorem dot_step (j : Fin n) (lay : RowLayout W p r n) (h : DotInv p r x z (j.val+1) s)
    (hx : Fits w x) (hz : Fits w z) (wide : dotWidth w n ≤ (W.env 0).width) :
    ∃ y, Traced W dotBody s y 7 edgeWrites (termLog p r x z j) ∧ DotInv p r x z j.val y := by
  have ww : w ≤ (W.env 0).width := by unfold dotWidth at wide; omega
  obtain ⟨a, read, live, left, right⟩ := Edge.load_exact j lay h.input h.live
    ((hx j).trans ww) ((hz j).trans ww)
  obtain ⟨y, add, next⟩ := mac_exact lay.room live left right (hx j) (hz j)
    ((tail_bits (product_bits hx hz) (j.val+1)).trans wide) ((Nat.le_add_right ..).trans wide)
  have path := read.seq add.toExactRun
  refine ⟨y, ⟨path, rfl, (loads_observed j lay h).seq read rfl add.accesses⟩,
    h.input.keep lay path.frame, ?_⟩
  rw [tail_step]
  exact next

/-- Exact dot product from the two resident rows, starting with arbitrary
accumulator, count, temporaries, and compiler control. -/
theorem dot_exact (lay : RowLayout W p r n) (h : EdgeInput p r x z s)
    (hx : Fits w x) (hz : Fits w z) (wide : dotWidth w n ≤ (W.env 0).width) :
    ∃ y, Traced W dotText s y (dotTicks n) edgeWrites (dotLog p r x z) ∧ y 22 = dot x z := by
  obtain ⟨a, init, live⟩ := Edge.zero_exact lay h.dim
  have first : Traced W (block Edge.zeroOps) s a 3 edgeWrites [none,none,none] :=
    ⟨init, rfl, Observed.ops _ (by simp [Edge.zeroOps, Named.Op.lower]) rfl⟩
  have start : DotInv p r x z n a := ⟨h.keep lay init.frame, by rw [tail_start]; exact live⟩
  have ctrl : ctl ∈ edgeWrites := mem_edgeWrites.mpr (.inr rfl)
  have bound : n ≤ W.hi := (Nat.le_add_left ..).trans lay.pEnd
  obtain ⟨y, path, done, _⟩ := Traced.countdown (reg := 21) (b := dotBody)
    (I := DotInv p r x z) (k := 7) (f := termLog p r x z) lay.room ctrl bound (fun _ => rfl)
    (fun _ _ inv => inv.live.count) (fun _ _ inv => inv.control lay)
    (fun j _ inv => dot_step j lay inv hx hz wide) start
  exact ⟨y, first.seq path, done.live.acc.trans (tail_end _)⟩

#print axioms dot_exact

end CVPRelease.ScoreRAM
