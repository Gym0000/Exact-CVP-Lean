import ExactCVP.ReleaseCachePriceInput

/-! # Actual instruction sums, prefixes and the 316-instruction layer -/

namespace CVPRelease.CachePrice

open LinftySVP.Algorithm (Memory State Program run instructionCost space bits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Data Column)
open Spec (Basis)
open RationalChart (projectOff)

variable {P : Program} {s z : State} {T C : ℕ}

/-- The same path witnesses exact program fetches, the actual clock delta
and the bound for every supported prefix. -/
structure Bill (P : Program) (s z : State) (T C : ℕ) : Prop where
  returned : run P T s = PMF.pure z
  fuel : T ≤ C
  time : z.time ≤ s.time + C
  trace : ∃ path ops, GaussRAM.PriceTrace P s z T path ops ∧
    z.time = s.time + ∑ i ∈ Finset.range T, instructionCost (path i).mem (ops i) ∧
    ∀ j ≤ T, ∀ v ∈ (run P j s).support,
      v.time = s.time + ∑ i ∈ Finset.range j, instructionCost (path i).mem (ops i) ∧
      v.time ≤ z.time

theorem bill (fuel : T ≤ C) (time : z.time ≤ s.time + C)
    {path ops} (tr : GaussRAM.PriceTrace P s z T path ops) : Bill P s z T C := by
  refine ⟨by rw [tr.path T le_rfl,tr.finish],fuel,time,path,ops,tr,tr.time,?_⟩
  intro j hj v hv
  rw [tr.path j hj,PMF.mem_support_pure_iff] at hv
  subst v
  have eq : (path j).time = s.time +
      ∑ i ∈ Finset.range j, instructionCost (path i).mem (ops i) := by
    induction j with
    | zero => simp [tr.start]
    | succ j ih =>
      rw [tr.next j hj, Finset.sum_range_succ, ← Nat.add_assoc, ← ih (by omega)]
      rfl
  refine ⟨eq, ?_⟩
  rw [eq,tr.time]
  exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.range_mono hj)) _

theorem Bill.prefix (h : Bill P s z T C) {j : ℕ} (hj : j ≤ T)
    {v : State} (hv : v ∈ (run P j s).support) : v.time ≤ s.time + C := by
  obtain ⟨_,_,_,_,all⟩ := h.trace
  exact (all j hj v hv).2.trans h.time

/-- Every nonempty placed fragment fits in the host. No bound on the
length of a following continuation is required to price the entry PC. -/
theorem placement {code : Program} {pc : ℕ} (site : At P pc code) (pos : 0 < code.length) :
    pc + code.length ≤ P.length ∧ pc.size ≤ P.length.size := by
  have lt : code.length - 1 < code.length := by omega
  have last := site _ lt
  have endp : pc + code.length ≤ P.length := by
    by_contra! bad
    rw [List.getElem?_eq_none (by omega)] at last
    exact (Nat.not_le.mpr lt) (List.getElem?_eq_none_iff.mp last.symm)
  exact ⟨endp, Nat.size_le_size (by omega)⟩

variable {m n b g F k : ℕ} {A : Basis m n} {t : Fin m → ℚ}
    {X : Data m n} {y : Column m} {D : ℤ}

open LayerCache (inputWindow text ticks writes next increment cacheBase)

/-- An exact run with a possibly dirty output interval. The conditional
cleanliness property in Preserved applies at every prefix. -/
structure LayerRun (b g F : ℕ) (X : Data m n) (y : Column m) (D : ℤ) (k : ℕ)
    (P : Program) (s z : State) : Prop where
  execution : LayerCache.Execution P s z F X y D k
  runs : Runs (inputWindow F X y D k) text s.mem (ticks m n k) (writes F m n k)
    (fun u => u = z.mem ∧ LayerCache.Result F X y D k u)
  prefixIn : PrefixIn text s.mem (ticks m n k) (writes F m n k)
  frame : SameOutside (writes F m n k) s.mem z.mem
  stores : WritePrefix P s (ticks m n k) (writes F m n k)
  pc : z.pc = s.pc + 316
  live : z.halted = false
  price : LayerCache.price F X y D s.pc ≤ layerFee b
  paid : Bill P s z (ticks m n k) (layerFee b)
  peak : z.peak ≤ max s.peak (space s.mem + 2*layerFee b)
  cursor : z.mem 185 = (↑(F + increment m n k : ℕ) : ℤ)
  advance : (z.mem 185).toNat - F ≤ layerRoom b
  bitsOut : bits (z.mem 185) ≤ cursorBits b
  cache : CacheRAM.Materialized (cacheBase F m n k) (LayerCache.current X y D k) z.mem
  during : ∀ j ≤ ticks m n k, ∀ v ∈ (run P j s).support, v.halted = false ∧
    SameOutside (writes F m n k) s.mem v.mem ∧
    LayerCache.Preserved g F (next F m n k) X y D k s.mem v.mem

theorem layer_of_execution (h : Sizes b X y D) (front : F.size ≤ b) (code : s.pc.size ≤ b)
    (lay : LayerCache.Layout g F m n) (entry : LayerCache.Input g F X y D k s.mem)
    (hk : k ≤ n) (e : LayerCache.Execution P s z F X y D k) :
    LayerRun b g F X y D k P s z := by
  have cap := h.price front code
  have pay := e.paid
  obtain ⟨_,_,tr,_⟩ := pay.trace
  have cost := bill ((LayerCache.fuel_le F X y D s.pc hk).trans cap)
    (pay.cost.trans (Nat.add_le_add_left cap _)) tr
  have cur := e.result.ports.cursor
  refine ⟨e,e.runs,pay.written,pay.frame,pay.stores,pay.pc,pay.live,cap,cost,
    pay.peak.trans (max_le_max le_rfl (Nat.add_le_add_left (Nat.mul_le_mul_left 2 cap) _)),
    ?_,?_,?_,e.result.materialized,fun _ hj _ hv => e.during lay entry hj hv⟩
  · rw [cur, LayerCache.affine]
  · rw [cur, Int.toNat_natCast]
    exact (layer_next h.rows h.rank F k).2.2
  · rw [cur, Setup.bits_nat]
    exact layer_bits h.rows h.rank front k

/-- Arbitrary live host, arbitrary old words above the frontier. -/
theorem layer (h : Instance b X y D A t) (front : F.size ≤ b) (code : s.pc.size ≤ b)
    (lay : LayerCache.Layout g F m n) (entry : LayerCache.Input g F X y D k s.mem)
    (hk : k ≤ n) (live : s.halted = false) (site : At P s.pc (LayerCache.program s.pc)) :
    ∃ z, LayerRun b g F X y D k P s z := by
  obtain ⟨z,_,placed⟩ := LayerCache.placed lay entry h.rep h.full hk live
  exact ⟨z,layer_of_execution h.toSizes front code lay entry hk (placed P site)⟩

/-- Direct specialization of the public release theorem. In addition to
the polynomial bill, retain both actual subcalls and the suffix instance. -/
theorem layer_release (h : Instance b X y D A t) (front : F.size ≤ b)
    (host : P.length.size ≤ b) (lay : LayerCache.Layout g F m n)
    (entry : LayerCache.Input g F X y D k s.mem) (hk : k ≤ n)
    (clean : Guest.Clean F s.mem) (live : s.halted = false)
    (site : At P s.pc (LayerCache.program s.pc)) :
    ∃ u z, LayerRun b g F X y D k P s z ∧
      LayerCache.Preparation P s u F X y D k ∧ LayerCache.Construction P u z F X y D k ∧
      Guest.Clean (z.mem 185).toNat z.mem ∧
      Instance (fields b) (LayerCache.columns X y k) (LayerCache.rhs X y k)
        (z.mem 181) (Projector.image A k) (projectOff A k t) := by
  obtain ⟨u,z,e,pre,post,_⟩ := LayerCache.release lay entry h.rep h.full hk clean live site
  have code := (placement site (by rw [LayerCache.length]; decide)).2.trans host
  have out := layer_of_execution h.toSizes front code lay entry hk e
  refine ⟨u,z,out,pre,post,?_,?_⟩
  · rw [e.result.ports.cursor,Int.toNat_natCast]
    exact (LayerCache.preserved lay entry (stop := next F m n k)
      (layer_next h.rows h.rank F k).1.le out.frame).clean clean
  · rw [e.result.ports.den]
    exact h.suffix hk

#print axioms LayerCache.text
#print axioms LayerCache.program
#print axioms bill
#print axioms layer
#print axioms layer_release

end CVPRelease.CachePrice
