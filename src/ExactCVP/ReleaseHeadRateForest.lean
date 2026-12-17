import ExactCVP.ReleaseHeadRatePlaced

/-! # One bound before opening any tree of a forest -/

namespace CVPRelease.HeadRate

open EndLeaf (Request)
open ForestLoop (Batch cursor Ready)
open FreshForest (args Ports Shared pre)
open ScalarBounds (bits)
open LinftySVP.Algorithm (Program State Memory)
open CVP.Parameters

variable {t : Batch} {D c pc step left p used : ℕ} {q : Request t.d t.r D c}
    {s : State} {P : Program} {old : Memory} {mode : Bool}
    {ports : Ports} {xs : List t.Row}

/-- The step is an optional allowance for a caller's entire turn.
Only its binary length is charged when estimating the largest
possible cursor. The head does not require the tail of the turn to exist. -/
def batchSize (t : Batch) (step pc : ℕ) :=
  t.j + bits t.k + bits t.base + 2*bits t.count + bits t.cap + t.n +
    bits step + bits pc + 2

def forestPrice (t : Batch) (q : Request t.d t.r D c) (step pc : ℕ) :=
  scalar (readerSize q + batchSize t step pc)

theorem batch_site (ports : Ports) (pc : ℕ) (top : p ≤ t.last step) (le : left ≤ t.count)
    (stored : used ≤ t.slots) :
    SiteSize (args t ports p used left) pc (batchSize t step pc) := by
  have slots : t.slots.size ≤ t.count.size + t.cap.size :=
    LeafPorts.Params.product_bits ..
  have length := ScalarBounds.size_mul slots (Setup.size_self t.n)
  have start : t.start.size ≤ t.base.size + (t.slots*t.n).size + 1 :=
    LeafPorts.Params.sum_bits ..
  have rounds := LeafPorts.Params.product_bits t.count step
  have last : (t.last step).size ≤ t.start.size + (t.count*step).size + 1 :=
    LeafPorts.Params.sum_bits ..
  have := Nat.size_le_size top
  have := Nat.size_le_size le
  have := Nat.size_le_size stored
  constructor <;> simp only [args,batchSize,ScalarBounds.bits_eq_size] <;> omega

theorem SiteSize.mono {a : TreeHead.Args} {u v : ℕ}
    (x : SiteSize a pc u) (h : u ≤ v) : SiteSize a pc v :=
  ⟨x.inner.trans h,x.marks.trans h,x.cursor.trans h,x.cap.trans h,x.used.trans h,
    x.concat.trans h,x.left.trans h,x.code.trans h⟩

/-- Even on different histories of a repeated site, no charge for a
post-draw width or for a fresh cursor is needed. -/
theorem every_tree (full : LinearIndependent ℚ q.A.col) (pos : 0 < q.Q)
    (top : p ≤ t.last step) (le : left ≤ t.count) (stored : used ≤ t.slots)
    (oldBases : Before (args t ports p used left)) (pc : ℕ) (mode : Bool) :
    Uniform t (args t ports p used left) q pc mode (forestPrice t q step pc) :=
  uniform (reader_of_le (Nat.le_add_right ..))
    ((batch_site ports pc top le stored).mono (Nat.le_add_left ..)) full pos oldBases le_rfl mode

/-- Apply the estimate to the precise arguments produced by activate.
The stronger placement result preserves all the caller's old frame
guarantees at the original handoff. -/
theorem execute (src : Shared mode t ports q old)
    (h : Ready t old step (left+1) xs s)
    (site : Guest.Placed P s.pc (pre mode s.pc)) :
    let a := args t ports (cursor s) xs.length (left+1)
    ∃ fuel price E μ, Placed mode t a q P s (forestPrice t q step s.pc) fuel price E μ := by
  intro a
  obtain ⟨e,chart⟩ := FreshForest.activate src h
  have u := every_tree e.valid.full e.valid.positive h.upper h.count
    ((Nat.le_add_right ..).trans h.room) (before_of_fit e.fit) s.pc mode
  apply placed e _ h.live site u
  unfold FreshForest.Chart at chart
  cases mode
  · exact chart
  · have ch : TreeHead.Cached.Chart (args t ports (cursor s) 0 0) q s.mem := chart
    exact (show TreeHead.Cached.Chart a q s.mem from ⟨ch.high,ch.room,ch.lines,ch.targets⟩)

/-- The first rank split includes the complete reserved prefix for
roots. This bound also handles the auxiliary repetition schedule. -/
theorem scheduled (v : ForestArgs.Args) (valid : v.Valid) (step pc : ℕ) :
    batchSize (Batch.fromArgs v) step pc ≤
      24*(2*v.n)*v.i + 33*v.scale + step.size + pc.size + 2 := by
  have hj : v.j ≤ 24*(2*v.n)*v.i :=
    (Nat.sub_le ..).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ v.ell_le))
  have := v.arrivals_bits
  have := v.reps_bits
  have := v.cap_bits
  have := v.scale_eq
  rw [batchSize,Batch.rank v valid]
  simp only [Batch.fromArgs,ScalarBounds.bits_eq_size]
  omega

/-- Separate rate assumptions for the count, cap, base, turn size,
mark count and PC allow each of them to grow exponentially. -/
theorem batch_rate {T : ℕ → ℕ → Batch} {step pc : Cost} {k f l a s p : ℝ}
    (hj : HasRate (fun n L => (T n L).j) 0)
    (hn : HasRate (fun n L => (T n L).n) 0)
    (hk : HasRate (fun n L => (T n L).k) k)
    (hf : HasRate (fun n L => (T n L).base) f)
    (hl : HasRate (fun n L => (T n L).count) l)
    (ha : HasRate (fun n L => (T n L).cap) a)
    (hs : HasRate step s) (hp : HasRate pc p) :
    HasRate (fun n L => batchSize (T n L) (step n L) (pc n L)) 0 := by
  have b := (hj.add (LinkRate.addressBits_rate hk)).add (LinkRate.addressBits_rate hf)
  have u := (b.add (LinkRate.scale_rate 2 (LinkRate.addressBits_rate hl))).add
    (LinkRate.addressBits_rate ha)
  simp only [batchSize,ScalarBounds.bits_eq_size]
  exact (((u.add hn).add (LinkRate.addressBits_rate hs)).add
    (LinkRate.addressBits_rate hp)).add (LinkRate.const_rate 2)

#print axioms batchSize
#print axioms forestPrice
#print axioms batch_site
#print axioms SiteSize.mono
#print axioms every_tree
#print axioms execute
#print axioms scheduled
#print axioms batch_rate

end CVPRelease.HeadRate
