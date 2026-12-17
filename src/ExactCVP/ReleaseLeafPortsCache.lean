import ExactCVP.ReleaseLeafPortsHandoff

/-! # Optional computation of the resident stride and variance pairs

The first two multiplications prepare the precision for the variance
routine. The following LeafPorts text remains standalone, so it computes
precision independently after measuring the cumulative total.
-/

namespace CVPRelease.LeafPorts

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open EndLeaf (Request)

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {d r D c k pc : ℕ} {q : Request d r D c} {a : Bases} {m u : Memory}
    {s z : State} {P : Program}

variable {v : VarianceRAM.Bases}

def precisionOps : Ops := [.mul r[255] r[226] r[226], .mul r[255] r[255] r[226]]
def cacheText : Text := .seq (block precisionOps) VarianceRAM.text
def cacheWrites (qs c : ℕ) := ({255} : Finset ℕ) ∪ VarianceRAM.writes qs c
def fromCache : Text := .seq cacheText combined
def cacheImage (pc : ℕ) : Program := fragment ctl (lowered fromCache) pc

theorem cache_size : (lowered cacheText).size = 112 := rfl
theorem cache_clean : coinFree (lowered cacheText) = true := rfl
theorem fromCache_size : (lowered fromCache).size = 712 := rfl

def fields (q : Request d r D c) :=
  VarianceRAM.fields (LevelReuse.prepare q.A q.t) q.M q.J q.hk q.base.variance

def cacheWindow (q : Request d r D c) (v : VarianceRAM.Bases) : Window :=
  let W := VarianceRAM.window v c (fields q).fieldBits q.base.leaf.p
  ⟨258,W.hi,W.width + 3*q.nOrig.size,Nat.le_refl _⟩

def cacheTicks (q : Request d r D c) := 2 + VarianceRAM.ticks c (fields q).fieldBits

/-- No entry value at 254, 255 or in the pair buffer. The descriptor
in 200 through 205 is the unmodified six-word variance descriptor. -/
structure CacheInput (q : Request d r D c) (a : Bases) (k : ℕ)
    (v : VarianceRAM.Bases) (m : Memory) : Prop where
  waiting : Waiting q a k m
  matchPtr : v.qs = a.qs
  desc : WordsAt m 200 (VarianceRAM.descriptor (fields q) v)
  cut : m 251 = (c : ℤ)
  dst : m 252 = (v.qs : ℤ)
  ds : WordsAt m v.d (vw (fields q).d)
  es : WordsAt m v.e (vw (fields q).e)
  deltas : WordsAt m v.delta (vw (fields q).delta)

private theorem prec_run {W : Window} {n : ℕ} (high : 256 < W.hi)
    (width : 3*n.size ≤ W.width) (orig : m 226 = (n : ℤ)) :
    Runs W (block precisionOps) m 2 {255} (fun u => u 255 = ((n^3 : ℕ) : ℤ)) := by
  have wide := width.trans (show W.width ≤ (W.env 0).width by simp only [Window.env]; omega)
  have sq := Params.product_bits n n
  have safe : safeBlock W precisionOps m := by
    simp [precisionOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,memoryAddresses,
      operands,Finsupp.update_apply,orig]
    simp only [← Nat.cast_mul,Setup.bits_nat,addressBits,FasterSVP.RAM.bitsN]
    omega
  have wr : writesIn {255} precisionOps m := by
    simp [precisionOps,writesIn,Named.Op.lower,writeAddress]
  apply (Edge.ExactRun.ofBlock precisionOps safe wr).runs
  simp [precisionOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,orig,pow_succ]

private theorem CacheInput.after (h : CacheInput q a k v m) (b : Layout q a)
    (sep : VarianceRAM.Separate v c) (f : SameOutside {255} m u)
    (p : u 255 = ((q.nOrig^3 : ℕ) : ℤ)) :
    VarianceRAM.Input (fields q) v q.base.leaf.p u ∧ Waiting q a k u := by
  have keep {i : ℕ} {xs : List ℤ} (data : WordsAt m i xs)
      (off : i+xs.length ≤ 255 ∨ 255 < i) : WordsAt u i xs := by
    intro j
    exact (f _ (by rw [Finset.mem_singleton]; omega)).trans (data j)
  have w := h.waiting
  refine ⟨VarianceRAM.input_iff.mpr ⟨keep h.desc (.inl (by simp [VarianceRAM.descriptor])),
    (f _ (by decide)).trans h.cut,(f _ (by decide)).trans h.dst,p,
    keep h.ds (.inr (by have := sep.dHigh; omega)),keep h.es (.inr (by have := sep.eHigh; omega)),
    keep h.deltas (.inr (by have := sep.deltaHigh; omega))⟩,
    ⟨(f _ (by decide)).trans w.children,(f _ (by decide)).trans w.sums,
    (f _ (by decide)).trans w.table, keep w.caller (.inl (by simp [extra])),
    ⟨?_,keep w.shared.records (.inr (by have := b.tableHigh; change 255 < a.table; omega))⟩,
    keep w.rows (.inr (by have := b.rowsHigh; omega)),
    keep w.matrix (.inr (by have := b.matHigh; omega))⟩⟩
  intro i
  have hi : 256 < (bases q a).sums := b.sumsHigh
  exact (f _ (by rw [Finset.mem_singleton]; omega)).trans (w.shared.cumulative i)

/-- Physical preparation of exactly the entry of the 35-instruction text. -/
theorem cache_runs (full : LinearIndependent ℚ q.A.col) (b : Layout q a)
    (apart : Apart q a) (sep : VarianceRAM.Separate v c) (h : CacheInput q a k v m) :
    Runs (cacheWindow q v) cacheText m (cacheTicks q) (cacheWrites a.qs c) (Input q a k) := by
  have t := VarianceRAM.tight sep (fields q).fieldBits q.base.leaf.p
  have l : VarianceRAM.Layout (cacheWindow q v) v c (fields q).fieldBits q.base.leaf.p :=
    ⟨sep,t.dEnd,t.eEnd,t.deltaEnd,t.qsEnd,Nat.le_add_right ..⟩
  have origin : m 226 = (q.nOrig : ℤ) := (wordsAt_cons.mp (wordsAt_cons.mp h.waiting.caller).2).1
  have start := prec_run l.room (n := q.nOrig) (Nat.le_add_left ..) origin
  unfold cacheWrites
  apply start.seq
  intro u f p
  obtain ⟨entry,wait⟩ := h.after b sep f p
  have scan := VarianceRAM.runs l entry le_rfl
  rw [h.matchPtr] at scan
  apply scan.result
  intro y fr out
  have prepared := out.prepared full
  rw [h.matchPtr] at prepared
  exact (wait.frame b apart fr).input prepared

#print axioms precisionOps
#print axioms cacheText
#print axioms fromCache
#print axioms cacheImage
#print axioms cache_runs

end CVPRelease.LeafPorts
