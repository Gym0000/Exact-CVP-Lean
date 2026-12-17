import ExactCVP.ReleaseCacheLeafInput

/-! # A coin-free fall-through from integer arrays to the existing leaf ports -/

namespace CVPRelease.CacheLeaf

open LinftySVP.Algorithm (Memory Program bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramRebase (Represents cache)
open LevelReuse (Cache)
open EndLeaf (Request)
open LeafPorts (Bases cacheText cacheWrites precisionOps)

variable {d r m c k : ℕ} {D : ℤ} {X : GramCore.Data m (15*d+r)} {y : GramCore.Column m}
    {q : Request d r m c} {C : Cache (15*d+r)}
    {a : Bases} {s : ShearRAM.Pointers} {v : VarianceRAM.Bases} {u : Memory} {W : Window}

/-- The first 131 instructions write the rows. The next two set precision
and the following 110 write the pairs and compute the reservation. -/
def prelude : Text := .seq ShearRAM.batchText cacheText
def text : Text := .seq prelude LeafPorts.combined
def image (pc : ℕ) : Program := fragment ctl (lowered text) pc

theorem prelude_size : (lowered prelude).size = 243 := rfl
theorem clean : coinFree (lowered prelude) = true := rfl
theorem text_size : (lowered text).size = 843 := rfl

/-- The actual cache supplies both word budgets. -/
def cacheWindow (C : Cache (15*d+r)) (q : Request d r m c) (v : VarianceRAM.Bases) : Window :=
  let V := VarianceRAM.window v c (fields C q).fieldBits q.base.leaf.p
  ⟨258, V.hi, max V.width (3*ScalarBounds.bits q.nOrig), Nat.le_refl _⟩

def window (C : Cache (15*d+r)) (q : Request d r m c)
    (s : ShearRAM.Pointers) (v : VarianceRAM.Bases) : Window :=
  let S := ShearRAM.window s (15*d+r) (shearBits C q) c
  let V := cacheWindow C q v
  ⟨258, max S.hi V.hi, max S.width V.width, Nat.le_refl _⟩

def cacheTicks (C : Cache (15*d+r)) (q : Request d r m c) :=
  2 + VarianceRAM.ticks c (fields C q).fieldBits

def ticks (C : Cache (15*d+r)) (q : Request d r m c) :=
  ShearRAM.batchTicks (15*d+r) (shearBits C q) c + cacheTicks C q

def writes (_ : Request d r m c) (a : Bases) (s : ShearRAM.Pointers) :=
  ShearRAM.batchWrites s.dst (15*d+r) c ∪ cacheWrites a.qs c

theorem ticks_eq (C : Cache (15*d+r)) (q : Request d r m c) :
    let n := 15*d+r
    let w := shearBits C q
    let H := (fields C q).fieldBits
    ticks C q = 27 + c*(24*n^2 + 24*n*w + 63*n + 24*w + 104*H + 165) := by
  intro n w H
  rw [ticks, cacheTicks, ShearRAM.batchTicks_eq, ShearRAM.ticks_eq, VarianceRAM.ticks_eq]
  dsimp only [n, w, H]
  ring

/-- Recovered ports and exact scan outputs coexist in a single memory. -/
structure Ready (C : Cache (15*d+r)) (q : Request d r m c) (a : Bases) (k : ℕ)
    (v : VarianceRAM.Bases) (u : Memory) : Prop where
  ports : LeafPorts.Input q a k u
  scan : Prepared q a.qs q.base.leaf.p u
  small : q.base.leaf.w ≤ VarianceRAM.rawWidth (fields C q).fieldBits
  source : VarianceRAM.Input (fields C q) v q.base.leaf.p u

/-- The intermediate entry computed by the two physical multiplications. -/
theorem precision_runs {n : ℕ} (high : 256 < W.hi) (wide : 3*n.size ≤ W.width)
    (orig : u 226 = (n : ℤ)) :
    Runs W (block precisionOps) u 2 {255} (fun z => z 255 = ((n^3 : ℕ) : ℤ)) := by
  have bound := wide.trans (show W.width ≤ (W.env 0).width by simp only [Window.env]; omega)
  have sq := LeafPorts.Params.product_bits n n
  have safe : safeBlock W precisionOps u := by
    simp [precisionOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
      operands, Finsupp.update_apply, orig]
    simp only [← Nat.cast_mul, Setup.bits_nat, addressBits, FasterSVP.RAM.bitsN]
    omega
  have wr : writesIn {255} precisionOps u := by
    simp [precisionOps, writesIn, Named.Op.lower, writeAddress]
  apply (Edge.ExactRun.ofBlock precisionOps safe wr).runs
  simp [precisionOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, orig, pow_succ]

theorem scan_layout (sep : VarianceRAM.Separate v c)
    (hi : (cacheWindow C q v).hi ≤ W.hi) (wide : (cacheWindow C q v).width ≤ W.width) :
    VarianceRAM.Layout W v c (fields C q).fieldBits q.base.leaf.p ∧ 3*q.nOrig.size ≤ W.width := by
  have b := VarianceRAM.tight sep (fields C q).fieldBits q.base.leaf.p
  refine ⟨⟨sep, b.dEnd.trans hi, b.eEnd.trans hi, b.deltaEnd.trans hi, b.qsEnd.trans hi,
    (le_max_left _ _).trans wide⟩, ?_⟩
  rw [← ScalarBounds.bits_eq_size]
  exact (le_max_right _ _).trans wide

theorem batch_layout (sep : ShearRAM.Separated s (15*d+r) c) :
    ShearRAM.BatchLayout (window C q s v) s (15*d+r) c := by
  have b := sep.batch (shearBits C q)
  exact ⟨⟨sep.line, b.lines.top.trans (le_max_left ..), sep.lines⟩,
    ⟨sep.target, b.targets.top.trans (le_max_left ..), sep.targets⟩,
    ⟨sep.matrix, b.matrix.top.trans (le_max_left ..), sep.shear⟩, sep.dst,
    b.top.trans (le_max_left ..)⟩

variable (rep : Represents X y D q.A q.t) (full : LinearIndependent ℚ q.A.col)
include rep full

theorem cache_runs_in (b : LeafPorts.Layout q a) (apart : LeafPorts.Apart q a)
    (sep : VarianceRAM.Separate v c) (h : CacheInput (cache D X y) q a k v u)
    (hi : (cacheWindow (cache D X y) q v).hi ≤ W.hi)
    (wide : (cacheWindow (cache D X y) q v).width ≤ W.width) :
    Runs W cacheText u (cacheTicks (cache D X y) q) (cacheWrites a.qs c)
      (Ready (cache D X y) q a k v) := by
  obtain ⟨l, width⟩ := scan_layout sep hi wide
  have orig : u 226 = (q.nOrig : ℤ) := (wordsAt_cons.mp (wordsAt_cons.mp h.waiting.caller).2).1
  apply (precision_runs l.room width orig).seq
  intro z fr prec
  obtain ⟨entry, wait⟩ := h.after b sep fr prec
  have scan := variance_runs rep full l entry
  rw [h.matchPtr] at scan
  apply scan.result
  rintro w f ⟨done, _, small, source⟩
  exact ⟨(wait.frame b apart f).input done, done, small, source⟩

theorem cache_runs (b : LeafPorts.Layout q a) (apart : LeafPorts.Apart q a)
    (sep : VarianceRAM.Separate v c) (h : CacheInput (cache D X y) q a k v u) :
    let F := cache D X y
    Runs (cacheWindow F q v) cacheText u (cacheTicks F q) (cacheWrites a.qs c)
      (Ready F q a k v) :=
  cache_runs_in rep full b apart sep h le_rfl le_rfl

theorem handoff (b : Layout q a s v) (h : Input (cache D X y) q a k s v u) :
    let F := cache D X y
    let n := 15*d+r
    Runs (window F q s v) ShearRAM.batchText u (ShearRAM.batchTicks n (shearBits F q) c)
      (ShearRAM.batchWrites s.dst n c) (fun z =>
        Input F q a k s v z ∧ CacheInput F q a k v z) := by
  intro F n
  apply (rows_runs rep full (batch_layout b.batch) (le_max_left ..) h.shear).result
  intro z fr out
  have src := h.frame b fr
  exact ⟨src, src.handoff b out.1⟩

/-- All three deterministic pieces in one window with one write prefix. -/
theorem runs (b : Layout q a s v) (h : Input (cache D X y) q a k s v u) :
    let F := cache D X y
    Runs (window F q s v) prelude u (ticks F q) (writes q a s) (Ready F q a k v) :=
  (handoff rep full b h).seq fun _ _ out =>
    cache_runs_in rep full b.ports b.apart b.scan out.2 (le_max_right ..) (le_max_right ..)

#print axioms prelude
#print axioms text
#print axioms image
#print axioms ticks
#print axioms window
#print axioms precision_runs
#print axioms ticks_eq
#print axioms cache_runs
#print axioms runs

end CVPRelease.CacheLeaf
