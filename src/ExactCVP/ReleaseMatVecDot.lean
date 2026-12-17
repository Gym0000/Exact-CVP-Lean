import ExactCVP.ReleaseMatVecCode

/-! # Signed scalar loop with a simultaneous load schedule -/

namespace CVPRelease.MatVec

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge
open scoped Matrix

open Chunks (Access indirect blockLog)

variable {W : Window} {s : Memory} {p q n w : ℕ} {x y : Vec n}

def reads (p q : ℕ) (x y : Vec n) (i : Fin n) : Log :=
  [none, none, none, some (.read (p+i.val) (x i)), some (.read (q+i.val) (y i)),
   none, none]

def dotLog (p q : ℕ) (x y : Vec n) : Log :=
  [none, none, none] ++ loopLog (reads p q x y) n le_rfl

theorem dotLog_length (p q : ℕ) (x y : Vec n) :
    (dotLog p q x y).length = dotTicks n := by
  rw [dotLog, List.length_append, loopLog_length (ticks := 7) (fun _ => rfl)]
  rfl

structure Scan (p q : ℕ) (x y : Vec n) (k : ℕ) (s : Memory) : Prop where
  input : EdgeInput p q x y s
  live : Live s k (partialDot x y k)

theorem Scan.control {k : ℕ} (h : Scan p q x y k s) (lay : RowLayout W p q n) :
    Scan p q x y k (s.update ctl 1) := by
  have ctrl : ctl ∈ edgeWrites := mem_edgeWrites.mpr (.inr rfl)
  refine ⟨h.input.keep lay ((SameOutside.refl edgeWrites s).update ctrl 1), ?_⟩
  constructor <;> simp [show ctl = 256 from rfl, Finsupp.update_apply, h.live.one,
    h.live.count, h.live.acc]

theorem mac_exact {k : ℕ} {a b c : ℤ} (room : 256 < W.hi)
    (live : Live s k c) (left : s 23 = a) (right : s 24 = b)
    (ha : bits a ≤ w) (hb : bits b ≤ w) (wc : bits c ≤ (W.env 0).width)
    (width : 2*w ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block macOps) s u 2 edgeWrites ∧ Live u k (a*b+c) := by
  have prod := mul_bits ha hb
  have safe : safeBlock W macOps s := by
    simp [macOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, live.acc, left, right, wc]
    omega
  have wr : writesIn edgeWrites macOps s := by
    simp [macOps, writesIn, Named.Op.lower, Op.writeAddress, mem_edgeWrites]
  refine ⟨_, ExactRun.ofBlock macOps safe wr, ?_⟩
  constructor <;> simp [macOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
    live.one, live.count, live.acc, left, right]

theorem Scan.round (i : Fin n) (h : Scan p q x y (i.val+1) s) (lay : RowLayout W p q n)
    (hx : Fits w x) (hy : Fits w y) (width : sumWidth w n ≤ (W.env 0).width) :
    (∃ u, ExactRun W dotBody s u 7 edgeWrites ∧ Scan p q x y i.val u) ∧
      Observed dotBody s (reads p q x y i) := by
  have ww : w ≤ (W.env 0).width := by unfold sumWidth at width; omega
  obtain ⟨u, load, live, a, b⟩ := load_exact i lay h.input h.live
    ((hx i).trans ww) ((hy i).trans ww)
  constructor
  · obtain ⟨v, add, next⟩ := mac_exact lay.room live a b (hx i) (hy i)
      ((partial_bits hx hy _).trans width) ((Nat.le_add_right ..).trans width)
    have path := load.seq add
    refine ⟨v, path, h.input.keep lay path.frame, ?_⟩
    rw [partial_step]
    exact next
  · have obs : Observed (block loadOps) s [none, none, none,
        some (.read (p+i.val) (x i)), some (.read (q+i.val) (y i))] := by
      apply Observed.ops _ (by simp [loadOps, Named.Op.lower])
      obtain ⟨⟨lp, _⟩, ⟨lq, _⟩⟩ := lay.addresses i
      have ep : ((p : ℤ) + i.val).toNat = p + i.val := by omega
      have eq : ((q : ℤ) + i.val).toNat = q + i.val := by omega
      have p21 : p + i.val ≠ 21 := by omega
      have p23 : p + i.val ≠ 23 := by omega
      have p24 : p + i.val ≠ 24 := by omega
      have q21 : q + i.val ≠ 21 := by omega
      have q23 : q + i.val ≠ 23 := by omega
      have q24 : q + i.val ≠ 24 := by omega
      simp [loadOps, blockLog, Named.Op.lower, Op.instruction, Op.eval, indirect,
        Finsupp.update_apply, h.live.one, h.live.count, h.input.left, h.input.right, ep, eq,
        p21, p23, p24, q21, q23, q24, h.input.xs i, h.input.ys i]
    have mac : Observed (block macOps) u [none, none] :=
      Observed.ops _ (by simp [macOps, Named.Op.lower]) rfl
    exact obs.seq load rfl mac

/-- Exactly two loads per visited column, with no payload assumptions outside the rows. -/
theorem dot_exact (lay : RowLayout W p q n) (input : EdgeInput p q x y s)
    (hx : Fits w x) (hy : Fits w y) (width : sumWidth w n ≤ (W.env 0).width) :
    ∃ u, ExactRun W dotText s u (dotTicks n) edgeWrites ∧ u 22 = dotProduct x y ∧
      Observed dotText s (dotLog p q x y) := by
  obtain ⟨u, init, live⟩ := zero_exact lay input.dim
  have start : Scan p q x y n u :=
    ⟨input.keep lay init.frame, by rw [partial_start]; exact live⟩
  have ctrl : ctl ∈ edgeWrites := mem_edgeWrites.mpr (.inr rfl)
  have hn : n ≤ W.hi := (Nat.le_add_left ..).trans lay.pEnd
  have step (j : ℕ) (v : Memory) (hj : j < n) (h : Scan p q x y (j+1) v) :=
    (Scan.round ⟨j, hj⟩ h lay hx hy width).1
  obtain ⟨v, path, done, _⟩ := ExactRun.countdown (r := 21) (I := Scan p q x y)
    lay.room ctrl hn (fun _ _ h => h.live.count) (fun _ _ h => h.control lay) step start
  have first : Observed (block zeroOps) s [none, none, none] :=
    Observed.ops _ (by simp [zeroOps, Named.Op.lower]) rfl
  refine ⟨v, init.seq path, done.live.acc.trans (partial_end ..), ?_⟩
  exact first.seq init rfl (Observed.countdown (reg := 21) (I := Scan p q x y)
    (f := reads p q x y) (ticks := 7) (fun _ => rfl)
    (fun _ _ h => h.live.count) (fun _ _ h => h.control lay) step
    (fun i _ h => (Scan.round i h lay hx hy width).2) start)

#print axioms dot_exact

end CVPRelease.MatVec
