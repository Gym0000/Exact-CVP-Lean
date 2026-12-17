import ExactCVP.ReleaseCacheLeafPrepare

/-! # Physical boundaries of the deterministic invocation in any live host -/

namespace CVPRelease.CacheLeaf

open LinftySVP.Algorithm (Memory Program State run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramRebase (Represents cache)
open LevelReuse (Cache)
open EndLeaf (Request)
open LeafPorts (Bases cacheText cacheWrites precisionOps)

variable {d r m c k i j : ℕ} {D : ℤ} {X : GramCore.Data m (15*d+r)} {y : GramCore.Column m}
    {q : Request d r m c} {C : Cache (15*d+r)}
    {a : Bases} {s : ShearRAM.Pointers} {v : VarianceRAM.Bases} {W : Window}
    {P : Program} {z u w : State}

def fee (C : Cache (15*d+r)) (q : Request d r m c)
    (s : ShearRAM.Pointers) (v : VarianceRAM.Bases) (pc : ℕ) :=
  (window C q s v).unit (pc+243) * ticks C q

theorem fee_eq (C : Cache (15*d+r)) (q : Request d r m c)
    (s : ShearRAM.Pointers) (v : VarianceRAM.Bases) (pc : ℕ) :
    let n := 15*d+r
    let w := shearBits C q
    let H := (fields C q).fieldBits
    let W := window C q s v
    let A := addressBits (max W.hi (pc+243))
    fee C q s v pc = (1 + 3*A + (W.width+A+3)^2) *
      (27 + c*(24*n^2 + 24*n*w + 63*n + 24*w + 104*H + 165)) := by
  rw [fee, MatVec.price_eq, ticks_eq]

/-- The precision and scan boundaries are part of this invocation. -/
structure Scan (C : Cache (15*d+r)) (q : Request d r m c) (a : Bases) (k : ℕ)
    (v : VarianceRAM.Bases) (W : Window) (P : Program) (u w : State) (j : ℕ) : Prop where
  paid : PickRow.Charged W P cacheText u w j (cacheTicks C q)
    (W.unit (u.pc+112) * cacheTicks C q) (cacheWrites a.qs c)
  ready : Ready C q a k v w.mem
  split : ∃ z i l, j = i+l ∧
    PickRow.Charged W P (block precisionOps) u z i 2 (W.unit (u.pc+2) * 2) {255} ∧
    VarianceRAM.Input (fields C q) v q.base.leaf.p z.mem ∧
    VarianceRAM.Execution W (z.pc+110) P z w (fields C q) v
      (fields C q).fieldBits q.base.leaf.p l ∧
    VarianceRAM.Schedule P (z.pc+48) z (fields C q) v 0 l

/-- The row pass ends at offset 131 and the joined code at offset 243. -/
structure Execution (C : Cache (15*d+r)) (q : Request d r m c) (a : Bases) (k : ℕ)
    (s : ShearRAM.Pointers) (v : VarianceRAM.Bases) (P : Program) (z w : State) (j : ℕ) : Prop where
  paid : PickRow.Charged (window C q s v) P prelude z w j (ticks C q)
    (fee C q s v z.pc) (writes q a s)
  ready : Ready C q a k v w.mem
  split : ∃ u i l, j = i+l ∧
    PickRow.Charged (window C q s v) P ShearRAM.batchText z u i
      (ShearRAM.batchTicks (15*d+r) (shearBits C q) c)
      ((window C q s v).unit (z.pc+131) * ShearRAM.batchTicks (15*d+r) (shearBits C q) c)
      (ShearRAM.batchWrites s.dst (15*d+r) c) ∧
    Input C q a k s v u.mem ∧ CacheInput C q a k v u.mem ∧
    Scan C q a k v (window C q s v) P u w l

variable (rep : Represents X y D q.A q.t) (full : LinearIndependent ℚ q.A.col)
include rep full

theorem cache_placed (b : LeafPorts.Layout q a) (apart : LeafPorts.Apart q a)
    (sep : VarianceRAM.Separate v c) (h : CacheInput (cache D X y) q a k v u.mem)
    (hi : (cacheWindow (cache D X y) q v).hi ≤ W.hi)
    (wide : (cacheWindow (cache D X y) q v).width ≤ W.width)
    (live : u.halted = false) (code : At P u.pc (fragment ctl (lowered cacheText) u.pc)) :
    ∃ w j, Scan (cache D X y) q a k v W P u w j := by
  obtain ⟨l, width⟩ := scan_layout sep hi wide
  have orig : u.mem 226 = (q.nOrig : ℤ) := (wordsAt_cons.mp (wordsAt_cons.mp h.waiting.caller).2).1
  obtain ⟨mem, i, steps, count, prec, fr, wr⟩ := precision_runs l.room width orig
  obtain ⟨z, eq, first⟩ := PickRow.returning live steps fr wr
  subst mem
  obtain ⟨entry, wait⟩ := h.after b sep fr prec
  have site : At P z.pc (fragment ctl (lowered VarianceRAM.text) z.pc) := by
    rw [first.pc]
    exact code.second
  obtain ⟨w, j, runAt⟩ := VarianceRAM.placed l entry le_rfl first.live
  have scan := runAt P site _ le_rfl
  have second : PickRow.Return W VarianceRAM.text z w j (VarianceRAM.writes v.qs c) :=
    ⟨first.live, scan.path, scan.pc, scan.live, scan.frame, scan.pre,
      fun host ins L fit => (runAt host ins L fit).span⟩
  have both := first.seq second
  have frame := scan.frame
  rw [h.matchPtr] at both frame
  obtain ⟨prepared, small⟩ := prepared rep full scan.result
  rw [h.matchPtr] at prepared
  exact ⟨w, i+j, both.charge LeafPorts.cache_clean (Nat.add_le_add count scan.count) le_rfl code,
    ⟨(wait.frame b apart frame).input prepared, prepared, small, scan.result.input⟩,
    z, i, j, rfl, first.charge rfl count le_rfl code.first, entry, scan,
    scan.schedule l le_rfl first.live site⟩

theorem placed (b : Layout q a s v) (h : Input (cache D X y) q a k s v z.mem)
    (live : z.halted = false) (code : At P z.pc (fragment ctl (lowered prelude) z.pc)) :
    ∃ w j, Execution (cache D X y) q a k s v P z w j := by
  obtain ⟨mem, i, steps, count, out, fr, wr⟩ := handoff rep full b h
  obtain ⟨u, eq, first⟩ := PickRow.returning live steps fr wr
  subst mem
  have site : At P u.pc (fragment ctl (lowered cacheText) u.pc) := by
    rw [first.pc]
    exact code.second
  obtain ⟨w, j, second⟩ := cache_placed rep full b.ports b.apart b.scan out.2
    (W := window (cache D X y) q s v) (le_max_right ..) (le_max_right ..) first.live site
  have both := first.seq second.paid.toReturn
  exact ⟨w, i+j, both.charge clean (Nat.add_le_add count second.paid.count) le_rfl code,
    second.ready, u, i, j, rfl, first.charge ShearRAM.batch_clean count le_rfl code.first,
    out.1, out.2, second⟩

omit rep full in
theorem Execution.physical (e : Execution C q a k s v P z w j) :
    let W := window C q s v
    let E := writes q a s
    let T := fee C q s v z.pc
    Runs W prelude z.mem (ticks C q) E (Ready C q a k v) ∧
    Steps W prelude z.mem w.mem j ∧ run P j z = PMF.pure w ∧
    w.pc = z.pc+243 ∧ w.halted = false ∧
    PrefixIn prelude z.mem j E ∧ SameOutside E z.mem w.mem ∧
    LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix.WritePrefix P z j E ∧
    (∀ i ≤ j, ∀ x ∈ (run P i z).support, SameOutside E z.mem x.mem) ∧
    (∃ states ops, GaussRAM.PriceTrace P z w j states ops ∧
      w.time = z.time + ∑ i ∈ Finset.range j, instructionCost (states i).mem (ops i)) ∧
    j ≤ ticks C q ∧ w.time ≤ z.time + T ∧ w.peak ≤ max z.peak (space z.mem + 2*T) ∧
    WordsAt w.mem a.rows q.base.leaf.problem.rows ∧
    WordsAt w.mem a.qs q.base.leaf.problem.widths ∧
    w.mem 212 = (q.base.leaf.w : ℤ) ∧ w.mem 254 = (LeafPorts.stride q : ℤ) ∧
    w.mem 213 = ((c * LeafPorts.stride q : ℕ) : ℤ) ∧
    LeafPorts.Input q a k w.mem ∧ ∀ extra, run P (j+extra) z = run P extra w := by
  have p := e.paid
  have h := e.ready
  exact ⟨p.runs p.count h, p.steps, p.returned, p.pc, p.live, p.written, p.frame, p.stores,
    fun _ hi _ hx => p.during hi hx, p.trace, p.count, p.cost, p.peak, h.ports.arrays.rows,
    h.ports.arrays.pairs, h.scan.peak, h.scan.stride, h.scan.total, h.ports, p.resume⟩

#print axioms clean
#print axioms fee_eq
#print axioms cache_placed
#print axioms placed
#print axioms Execution.physical

end CVPRelease.CacheLeaf
