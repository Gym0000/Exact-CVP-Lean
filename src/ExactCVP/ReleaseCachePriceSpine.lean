import ExactCVP.ReleaseCachePriceLayer

/-! # The actual descending loop and its ordered record bank -/

namespace CVPRelease.CachePrice

open LinftySVP.Algorithm (Memory State Program run bits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Data Column)
open GramRebase (cache)
open LevelReuse (Cache)
open Spec (Basis)
open PickScan (Fraction)
open CVPBase (gsLengthSq)
open Spine (plan)
open SpineRAM (top text writes fuel address timeBound workspace)
open WindowStep (inputBits)

variable {m n b a d L : ℕ} {A : Basis m n} {t : Fin m → ℚ}
    {X : Data m n} {y : Column m} {D : ℤ} {C : Cache n} {q : ℚ} {p : Fraction}
    {s z : State} {P : Program}

/-- The record bank, clock, and write set all belong to the same placed
run. The Runs witness below even uses exact fuel and fixes the return memory. -/
structure SpineRun (b a d L : ℕ) (A : Basis m n) (q : ℚ) (C : Cache n) (p : Fraction)
    (P : Program) (s z : State) : Prop where
  placed : SpineRAM.Placed a d (gsLengthSq A) q C p P s z L
  runs : Runs (workspace a d C p) text s.mem (fuel (gsLengthSq A) q C p)
    (writes d (plan (gsLengthSq A) q n).length)
    (fun u => u = z.mem ∧ SpineRAM.Output a d (gsLengthSq A) q C p u)
  prefixIn : PrefixIn text s.mem (fuel (gsLengthSq A) q C p)
    (writes d (plan (gsLengthSq A) q n).length)
  frame : SameOutside (writes d (plan (gsLengthSq A) q n).length) s.mem z.mem
  stores : WritePrefix P s (fuel (gsLengthSq A) q C p) (writes d (plan (gsLengthSq A) q n).length)
  bound : timeBound n (inputBits C p) (address a d n L) ≤ spineFee b
  paid : Bill P s z (fuel (gsLengthSq A) q C p) (spineFee b)
  raw : rawAt s.mem 212 = p
  first : SpineRAM.readInput z.mem d = p
  cursor : z.mem 217 = (top d (plan (gsLengthSq A) q n).length : ℤ)
  advance : 6 ≤ (z.mem 217).toNat - d ∧ (z.mem 217).toNat - d ≤ spineRoom b
  bitsOut : bits (z.mem 217) ≤ cursorBits b
  backwards : SpineRAM.readBackwards n z.mem = SpineBudget.backwards A q
  shared : ∀ (v : Fin m → ℚ) (r : ℕ),
    SpineLaw.Agreement A v q r (SpineRAM.readBackwards n z.mem)
  during : ∀ j ≤ fuel (gsLengthSq A) q C p, ∀ v ∈ (run P j s).support,
    SpineRAM.Prefix a d C p (plan (gsLengthSq A) q n).length L s z v ∧
    (∀ i, 257 ≤ i → i < d → v.mem i = s.mem i) ∧
    ∀ i ≥ (z.mem 217).toNat, v.mem i = s.mem i

theorem spine_of_placed (hn : n ≤ b) (width : inputBits C p ≤ fields b) (base : a.size ≤ b)
    (dest : d.size ≤ b) (code : L.size ≤ b+9) (positive : 0 < q)
    (e : SpineRAM.Placed a d (gsLengthSq A) q C p P s z L) :
    SpineRun b a d L A q C p P s z := by
  have cap := time_le hn width (address_le hn base dest code)
  have out := e.proof.output
  have path := e.proof.path
  have x := e.proof.input
  obtain ⟨_,_,tr,_⟩ := e.prices
  have paid := bill ((e.count.trans (steps_le _ _ _)).trans cap)
    (e.time.trans (Nat.add_le_add_left cap _)) tr
  have ptr := plan_top hn (gsLengthSq A) q d
  have pos := (Spine.length_plan (gsLengthSq A) q n).1
  refine ⟨e,⟨z.mem,_,path.steps,le_rfl,⟨rfl,out⟩,path.frame,path.writes⟩,
    path.writes,path.frame,e.stores,cap,paid,?_,?_,out.cursor,?_,?_,?_,
    SpineLaw.output out positive e.value,?_⟩
  · rw [rawAt, x.num, show 212+1 = (213 : ℕ) from rfl, x.den]
  · exact SpineRAM.read_input (out.rows 0 pos)
  · rw [out.cursor, Int.toNat_natCast]
    exact ⟨Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact ptr.1),ptr.2.2.1⟩
  · rw [out.cursor, Setup.bits_nat]
    exact ptr.2.2.2 dest
  · rw [SpineBudget.backwards_eq]
    exact (out.readback e.proof.chain e.value).2
  · intro j hj v hv
    have r := e.resources j hj v hv
    refine ⟨r,fun i lo hi => r.frame i ?_,fun i hi => r.frame i ?_⟩
    · rw [SpineRAM.mem_writes]
      rintro (hit | hit)
      · have := SpineRAM.bank_low hit
        omega
      · omega
    · rw [out.cursor, Int.toNat_natCast] at hi
      rw [SpineRAM.mem_writes]
      rintro (hit | hit)
      · have := SpineRAM.bank_low hit
        have := e.layout.dest
        unfold top at hi
        omega
      · omega

/-- Direct application at any placement and any caller code limit.
The cache may lie on either side of the record reservation. -/
theorem spine (h : Instance b X y D A t) (seed : Seed b p q)
    (base : a.size ≤ b) (dest : d.size ≤ b) (code : L.size ≤ b+9)
    (lay : SpineRAM.Layout a d n) (entry : WindowStep.Input a 0 (cache D X y) p s.mem)
    (ptr : s.mem 217 = (d : ℤ)) (live : s.halted = false)
    (site : At P s.pc (SpineRAM.program s.pc)) (limit : s.pc+230 ≤ L) :
    ∃ z, SpineRun b a d L A q (cache D X y) p P s z := by
  obtain ⟨z,_,go⟩ := SpineRAM.placed h.rep h.full lay seed.positive seed.value entry ptr live
  exact ⟨z,spine_of_placed h.rank (h.toSizes.inputBits seed.toRaw) base dest code
    seed.positive (go P site L limit)⟩

/-- Specialization of SpineRAM.release to the *physical* seed words.
In particular neither field is replaced by a reduced numerator or denominator. -/
theorem spine_release (h : Instance b X y D A t)
    (base : a.size ≤ b) (dest : d.size ≤ b) (code : s.pc.size ≤ b)
    (lay : SpineRAM.Layout a d n) (rank : s.mem 205 = (n : ℤ))
    (loc : s.mem 210 = (a : ℤ)) (off : s.mem 211 = 0)
    (resident : CacheRAM.Materialized a (cache D X y) s.mem)
    (num : bits (s.mem 212) ≤ b) (den : bits (s.mem 213) ≤ b)
    (pos : 0 < (s.mem 212 : ℚ) / s.mem 213)
    (ptr : s.mem 217 = (d : ℤ)) (live : s.halted = false)
    (site : At P s.pc (SpineRAM.program s.pc)) :
    ∃ z, SpineRun b a d (s.pc+230) A ((s.mem 212 : ℚ) / s.mem 213)
      (cache D X y) (rawAt s.mem 212) P s z := by
  obtain ⟨_,_,z,e,_⟩ := SpineRAM.release h.rep h.full lay.high lay.dest lay.separate
    rank loc off resident pos ptr live site
  have raw : Raw b (rawAt s.mem 212) := ⟨num,den⟩
  exact ⟨z,spine_of_placed h.rank (h.toSizes.inputBits raw) base dest (code_end code) pos e⟩

/-- Only identifying a *filtered* request needs the cut test. The price
and shared trace already hold before that test. -/
theorem SpineRun.payment (h : SpineRun b a d L A q C p P s z)
    {r : ℕ} (ok : GridSolve.allowed A r q = true) (t : Fin m → ℚ) (u : ℕ) :
    SpineBudget.Payment A t q r u (SpineRAM.readBackwards n z.mem) := by
  have law := h.shared t (SpineLaw.confidence n)
  have tr := h.placed.proof.chain
  have pos := (tr.context _ (List.mem_of_mem_head? (Spine.head_plan (gsLengthSq A) q n))).positive
  exact SpineBudget.payment law pos ok u

#print axioms SpineRAM.text
#print axioms SpineRAM.program
#print axioms spine_of_placed
#print axioms spine
#print axioms spine_release
#print axioms SpineRun.payment

end CVPRelease.CachePrice
