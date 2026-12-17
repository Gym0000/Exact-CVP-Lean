import ExactCVP.ReleaseFuelRateRead

/-!
# Realizability and rates for the entire chronological family

This specialization uses adjacent input arrays above the canonical basis
fields. Each invocation can reuse dirty storage. Packing the next entry
and choosing a new query are caller responsibilities, accounted for in
the separate gap when invocations are linked.
-/
namespace CVPRelease.FuelRate

open LinftySVP.Algorithm (Program State Memory)
open CVP.Parameters (Schedule Cost Fits HasRate alpha)
open LinkRate (const_rate mul_zero_rate scale_rate rank_rate length_rate)
open Spec (Basis Coeff cvpBits)
open ForestInput (moving prefixOf)
open FinishRate (size_rate)

variable {m n L N i k : ℕ} {A B : Basis m n} {t : Fin m → ℚ} {sch : Schedule}
    {us : List (Coeff n)} {tags : Tags n} {site : ℕ → Site} {roots : ℕ → List (Coeff n)}
    {S : Program} {U : Cost} {st : CVPBase.LLLState m n} {ρ δ : ℝ}

theorem Scan.relocate (scan : Scan A t sch us tags site roots N) (sites : ℕ → Site) :
    Scan A t sch us tags sites roots N := ⟨scan.length,scan.support⟩

theorem full_scan (A : Basis m n) (t : Fin m → ℚ) (sch : Schedule) (us : List (Coeff n))
    (tags : Tags n) :
    ∃ roots, ∀ site, Scan A t sch us tags site roots (slots A sch tags).length := by
  choose roots support using fun i => (Slot.forest A t sch (turn A sch tags i)).support_nonempty
  refine ⟨roots,fun _ => ⟨le_rfl,fun i hi => ?_⟩⟩
  have law := support i
  rw [turn,List.getElem?_eq_getElem hi] at law
  exact law

/-- Place the fields at 258 and use exactly the selected movement
prefix, independently of the variable number of raw roots. -/
def denseSites (A : Basis m n) (sch : Schedule) (us : List (Coeff n)) (tags : Tags n)
    (roots : ℕ → List (Coeff n)) (pc : ℕ) (i : ℕ) : Site :=
  let depth := match turn A sch tags i with
    | .first _ => CVP.Parameters.cold sch n
    | .side _ _ _ _ => CVP.Parameters.hot sch n
  packedSite 258 m n (prefixOf A depth 4 us).length (roots i).length pc

def denseCalls (A : Basis m n) (t : Fin m → ℚ) (sch : Schedule) (us : List (Coeff n))
    (tags : Tags n) (roots : ℕ → List (Coeff n)) (pc : ℕ) :=
  calls A t sch us tags (denseSites A sch us tags roots pc) roots

theorem dense_eq (A : Basis m n) (t : Fin m → ℚ) (sch : Schedule) (us : List (Coeff n))
    (tags : Tags n) (roots : ℕ → List (Coeff n)) (pc i : ℕ) :
    let c := denseCalls A t sch us tags roots pc i
    c = packed 258 c.A c.t c.us c.raw c.a c.d c.x c.y c.b c.q pc := by
  simp only [denseCalls,calls,denseSites]
  cases turn A sch tags i <;> rfl

/-- A data-independent bound for all dense input frontiers. It is used
only through its width in both the gap and the initial cursor budgets. -/
def inputEnd (sch : Schedule) (n L : ℕ) :=
  258+(2+2*(L*n))+L*n+L+scheduleMass sch n L*n+scheduleMass sch n L*n

theorem inputEnd_rate (fit : Fits sch ρ δ) : HasRate (inputEnd sch) (directExponent sch) := by
  have entries := mul_zero_rate length_rate rank_rate
  have fixed := (((const_rate 258).add ((const_rate 2).add (scale_rate 2 entries))).add
    entries).add length_rate
  have rows := mul_zero_rate (mass_rate fit) rank_rate
  exact ((fixed.raise (savings fit).2.2.2).add rows).add rows

def densePrice (sch : Schedule) (n L P : ℕ) :=
  let w := Moves.bits (inputEnd sch n L)
  schedulePrice sch n L (P+9) w w

theorem densePrice_rate {PC : Cost} (fit : Fits sch ρ δ) (pc : HasRate PC 0) :
    HasRate (fun n L => densePrice sch n L (PC n L)) (directExponent sch) := by
  have width := size_rate (inputEnd_rate fit)
  simp only [densePrice,Moves.bits_eq]
  exact (schedule_rates fit (pc.add (const_rate 9)) width width).2.1

private theorem dense_entry {c : Call} {pc : ℕ}
    (eq : c = packed 258 c.A c.t c.us c.raw c.a c.d c.x c.y c.b c.q pc)
    (h : Issued c L) (clock peak : ℕ) (old : Memory) :
    ∃ s, s.pc = pc ∧ s.time = clock ∧ s.peak = peak ∧ Loaded c s ∧
      s.mem 126 = old 126 ∧ ∀ i ≥ c.plan.free, s.mem i = old i := by
  obtain ⟨s,whereAt,time,space,ready,reg,tail⟩ := exists_ready (by decide : 258 ≤ 258)
    c.A c.t c.us c.raw c.a c.d h.valid.1 h.valid.2 c.b h.pos pc clock peak old
  refine ⟨s,whereAt,time,space,?_,reg,?_⟩
  · rw [eq]; exact ready.toLoaded
  · rw [eq]; exact tail

private theorem dense_end {c : Call} {pc : ℕ}
    (eq : c = packed 258 c.A c.t c.us c.raw c.a c.d c.x c.y c.b c.q pc)
    (h : Issued c L) (rank : c.n = n) (weight : c.weight ≤ scheduleMass sch n L) :
    c.plan.free ≤ inputEnd sch n L ∧ c.pc.size ≤ pc.size+9 ∧ c.p.size ≤ pc.size+9 := by
  have km : c.K ≤ scheduleMass sch n L := Nat.le_of_succ_le (c.tail.counters.2.1.trans weight)
  have rm : c.R ≤ scheduleMass sch n L := Nat.le_of_succ_le (c.tail.counters.1.trans weight)
  have rows : c.m ≤ L := h.data.rows
  rw [eq]
  refine ⟨?_,Nat.le_add_right ..,(show (258:ℕ).size = 9 from rfl).le.trans (Nat.le_add_left ..)⟩
  change 258+(2+2*(c.m*c.n))+c.m*c.n+c.m+c.K*c.n+c.R*c.n ≤ _
  unfold inputEnd
  rw [rank]
  gcongr

/-- For every actual shared movement sample and supported list of raw
draws there are entry and return states at any requested relocation. This
uses no assumptions about loading, gaps, cap values or initial workspace. -/
theorem dense_schedule (ok : Regime.Valid sch n)
    (h : InputBounds.BeforeTables B t st L k)
    (move : us ∈ (moving st.basis RecPlan.fair (NetCall.service S U) sch 4).support)
    (scan : Scan st.basis t sch us tags site roots N)
    (pre post : Program) (clock peak : ℕ → ℕ) (old : ℕ → Memory) :
    let C := denseCalls st.basis t sch us tags roots pre.length
    let H := pre ++ ListFuel.program pre.length ++ post
    let F := inputEnd sch n L
    ∃ (x z : ℕ → State) (ticks : ℕ → ℕ),
      (∀ i < N, (x i).pc = pre.length ∧ (x i).time = clock i ∧ (x i).peak = peak i ∧
        (x i).mem 126 = old i 126 ∧ ∀ a ≥ (C i).plan.free, (x i).mem a = old i a) ∧
      Physical sch n L (pre.length.size+9) F.size F C (fun _ => F) N (fun _ => H) x z ticks ∧
      ∀ j ≤ N, (∑ i ∈ Finset.range j, ticks i) ≤ densePrice sch n L pre.length.size ∧
        (∑ i ∈ Finset.range j, elapsed x z i) ≤ densePrice sch n L pre.length.size := by
  intro C H F
  have inv : Inventory sch n L C N :=
    (scan.relocate (denseSites st.basis sch us tags roots pre.length)).inventory ok h move
  have loc (i : ℕ) (hi : i < N) :
      (C i).plan.free ≤ F ∧ (C i).pc.size ≤ pre.length.size+9 ∧ (C i).p.size ≤ pre.length.size+9 := by
    have le := inv.weight
    rw [FinishRate.total_eq] at le
    have wt : (C i).weight ≤ scheduleMass sch n L := (Finset.single_le_sum
      (f := fun j => (tails C j).weight) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)).trans le
    exact dense_end (dense_eq ..) (inv.issued i hi).1 (inv.issued i hi).2 wt
  have sched : Run sch n L (pre.length.size+9) F.size F C (fun _ => F) N :=
    ⟨inv,fun i hi => (loc i hi).2,le_rfl,fun i hi => (loc i hi).1,fun _ _ => Nat.le_add_left ..⟩
  have load (i : ℕ) : ∃ s : State, i < N → s.pc = pre.length ∧ s.time = clock i ∧
      s.peak = peak i ∧ Loaded (C i) s ∧ s.mem 126 = old i 126 ∧
      ∀ a ≥ (C i).plan.free, s.mem a = old i a := by
    by_cases hi : i < N
    · obtain ⟨s,r⟩ := dense_entry (dense_eq st.basis t sch us tags roots pre.length i)
        (inv.issued i hi).1 (clock i) (peak i) (old i)
      exact ⟨s,fun _ => r⟩
    · exact ⟨⟨0,0,false,0,0⟩,fun bad => (hi bad).elim⟩
  choose x start using load
  have here (i : ℕ) (hi : i < N) : Guest.Placed H (x i).pc (ListFuel.program (x i).pc) := by
    rw [(start i hi).1]
    exact PublicCopy.placed_append pre post ListFuel.program
  obtain ⟨z,ticks,run⟩ := sched.physical (H := fun _ => H)
    (fun i hi => (start i hi).2.2.2.1) here
  refine ⟨x,z,ticks,?_,run,fun j hj => ?_⟩
  · intro i hi
    obtain ⟨pc,time,space,_,frame⟩ := start i hi
    exact ⟨pc,time,space,frame⟩
  · rw [densePrice,Moves.bits_eq]
    exact ⟨(run.sums hj).1.trans (run.time hj),run.time hj⟩

#print axioms full_scan
#print axioms inputEnd
#print axioms densePrice
#print axioms densePrice_rate
#print axioms dense_schedule

end CVPRelease.FuelRate
