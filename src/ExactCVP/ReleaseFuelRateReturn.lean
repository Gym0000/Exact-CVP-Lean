import ExactCVP.ReleaseFuelRateBill

/-! # Sparse writes, protected inputs, and the physical return contract -/
namespace CVPRelease.FuelRate

open LinftySVP.Algorithm (State Program run space WellFormed bits)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.RAM.Lib (WordsAt rg)
open RSA.RAM.Lib.Compose (mem_rg)
open FinishRate (cells cellBits correctionCells)
open CorrSpace (Plan)

variable {c : Call} {s z v u : State} {H : Program} {i k j : ℕ}

/-- A sparse cardinality estimate. The end address includes three parity
dictionaries, while this allowance counts only the writes to their keys. -/
def writeLimit (m n R K : ℕ) := 257 + correctionCells m n R K + (158 + R*(8+2*n))

private theorem cover (d : FinishRate.Call) :
    FinishRate.footprint d ⊆
      (rg 0 257 ∪ rg d.p.free (correctionCells d.m d.n d.R d.K)) ∪ d.lastWrites := by
  intro x hx
  by_cases low : x < 257
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_rg.mpr ⟨Nat.zero_le _,low⟩))
  have room := d.p.order d.m d.n d.K d.R
  have le : d.survivors.length ≤ d.R := List.length_filterMap_le ..
  have used : d.p.free + d.survivors.length*d.n ≤ d.p.base d.n d.R :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _
  simp only [FinishRate.footprint,Finset.mem_union,CorrSpace.mem_writes,Finset.mem_insert,
    Finset.mem_singleton,CorrPass.mem_footprint,FinishRate.Call.cfg,Plan.cp_eq,Plan.up_eq] at hx
  simp only [Finset.mem_union,mem_rg,← FinishRate.stop_eq]
  rcases hx with h | h | h | h
  · exact .inl (.inr (by omega))
  · omega
  · simp only [Plan.config] at h
    exact .inl (.inr (by omega))
  · exact .inr h

theorem sparse (h : 0 < c.q) : (footprint c).card ≤ writeLimit c.m c.n c.R c.K := by
  let D := correctionCells c.m c.n c.R c.K
  have sub : footprint c ⊆ (rg 0 257 ∪ rg c.plan.free D) ∪ c.tail.lastWrites := by
    intro x hx
    by_cases low : x ≤ 256
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_rg.mpr ⟨Nat.zero_le _,by omega⟩))
    apply cover c.tail
    simp only [footprint, Finset.mem_union, CorrFuel.mem_writes, ListFuel.writes,
      Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with early | port | last
    · omega
    · omega
    · exact last
  have last : c.tail.lastWrites.card ≤ 158 + c.R*(8+2*c.n) := by
    have le := CleanSetup.space_bound (D := c.tail.desc) (Represent.canonical c.A c.t)
      h c.kept
    exact le.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ c.lengths.2) _)
  refine (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add ((Finset.card_union_le ..).trans ?_) last))
  simp [rg,D]

/-- Every execution fact, including the exact bill and return registers,
uses the same endpoint and the first fall-through tick. -/
structure Placed (c : Call) (H : Program) (s z : State) (k : ℕ) : Prop where
  stages : ∃ v u i j, Path c H s v u z i j ∧ k = i+(5+j)
  law : run H k s = PMF.pure z
  pc : z.pc = s.pc+790
  live : z.halted = false
  well : WellFormed z
  peak : z.peak ≤ max s.peak (space s.mem) + 2*(z.time-s.time)
  charged : s.time+k ≤ z.time
  time : z.time ≤ s.time+c.price
  bill : DenomRAM.Billed H s z k
  inside : CorrFrame.Within H s k s.pc 790
  writes : WritePrefix H s k (footprint c)
  frame : SameOutside (footprint c) s.mem z.mem
  out : CleanSetup.Output c.tail.desc c.kept.length c.result z.mem
  during : ∀ j ≤ k, ∀ w ∈ (run H j s).support,
    w.halted = false ∧ s.time ≤ w.time ∧ w.time ≤ z.time ∧ w.peak ≤ z.peak ∧
    SameOutside (footprint c) s.mem w.mem ∧ Arrays c w.mem ∧
    ∀ a, 256 < a → (a < c.plan.free ∨ c.endAt ≤ a) → w.mem a = s.mem a

theorem Path.placed (h : Path c H s v u z i k) : Placed c H s z (i+(5+k)) := by
  have supp : z ∈ (run H (i+(5+k)) s).support := by rw [h.law]; simp
  refine ⟨⟨v,u,i,k,h,rfl⟩,h.law,h.pc,h.last.live,h.peak.1,h.peak.2,
    PublicCopy.live_ticks supp h.last.live,h.time,h.billed,h.inside,h.writes,
    h.writes.frame _ le_rfl _ supp,h.out,?_⟩
  intro l le w hw
  obtain ⟨z',hz,rest⟩ := LinftySVP.Algorithm.run_support_extend H s w le hw
  rw [h.law, PMF.mem_support_pure_iff] at hz
  subst z'
  obtain ⟨later,peak⟩ := FasterSVP.RAM.run_mono H _ w z rest
  have fr := h.writes.frame l le w hw
  have keep (a : ℕ) (hi : 256 < a) (away : a < c.plan.free ∨ c.endAt ≤ a) :
      w.mem a = s.mem a := by
    apply fr
    intro hit
    have := h.zone hi hit
    omega
  exact ⟨GridRAM.live_prefix h.law h.last.live le hw,(FasterSVP.RAM.run_mono H l s w hw).1,
    later,peak,fr,h.first.ready.keep (fun a hi lo => keep a hi (.inl lo)),keep⟩

theorem placed (h : Ready c s) (here : Guest.Placed H s.pc (ListFuel.program s.pc)) :
    ∃ z k, Placed c H s z k := by
  obtain ⟨v,u,z,i,k,a⟩ := path h here
  exact ⟨z,_,a.placed⟩

namespace Placed

variable (h : Placed c H s z k)
include h

theorem ready : Ready c s := by
  obtain ⟨_,_,_,_,r,_⟩ := h.stages
  exact r.first.ready

theorem member : z ∈ (run H k s).support := by rw [h.law]; simp

theorem resume (extra : ℕ) : run H (k+extra) s = run H extra z :=
  Input.continue_run h.law extra

theorem price : k ≤ z.time - s.time ∧ z.time - s.time ≤ c.price := by
  have := h.charged
  have := h.time
  omega

theorem localRun : FlagImage.Local H s z c.price :=
  ⟨⟨k,h.price.1.trans h.price.2,h.law⟩,h.time,h.live⟩

/-- Uniqueness applies even if the two descriptions of the entry differ. -/
theorem unique {d : Call} {w : State} (other : Placed d H s w j) :
    k = j ∧ z = w := by
  rcases lt_trichotomy k j with lt | eq | gt
  · have := (other.inside _ lt _ h.member).2.1
    rw [h.pc] at this
    exact (Nat.lt_irrefl _ this).elim
  · subst j
    exact ⟨rfl,Correction.pure_eq (h.law.symm.trans other.law)⟩
  · have := (h.inside _ gt _ other.member).2.1
    rw [other.pc] at this
    exact (Nat.lt_irrefl _ this).elim

theorem arrays : Arrays c z.mem := (h.during _ le_rfl _ h.member).2.2.2.2.2.1

theorem before : FlagBank.Before c.plan.free s.mem z.mem :=
  fun a lo hi => (h.during _ le_rfl _ h.member).2.2.2.2.2.2 a (by omega) (.inl hi)

theorem fields (room : c.p + (Spec.basisFields c.A).length ≤ c.plan.free) :
    WordsAt z.mem c.p (Spec.basisFields c.A) :=
  fun l => (h.before _ (h.ready.high.trans (Nat.le_add_right ..))
    ((Nat.add_lt_add_left l.isLt _).trans_le room)).trans (h.ready.fields l)

theorem tail (a : ℕ) (ha : c.endAt ≤ a) : z.mem a = s.mem a := by
  have base := h.ready.bounds.high
  have := c.capacity
  exact (h.during _ le_rfl _ h.member).2.2.2.2.2.2 a (by omega) (.inr ha)

/-- Cleanliness from the old tail, or simply from the returned address.
No words in the allocated interval have to start at zero. -/
theorem clean {F : ℕ} (le : F ≤ c.endAt) (free : Guest.Clean F s.mem) :
    Guest.Clean (z.mem 248).toNat z.mem := by
  rw [h.out.next,Int.toNat_natCast]
  exact fun a ha => (h.tail a ha).trans (free _ (le.trans ha))

theorem readback :
    z.mem 41 = (c.result.length : ℤ) ∧ z.mem 218 = (c.dest : ℤ) ∧
    z.mem 248 = (c.endAt : ℤ) ∧ Edge.TableAt z.mem (z.mem 218).toNat c.result.get ∧
    TrimRAM.readRows c.n z.mem = c.result ∧
    TrimRAM.readRows c.n z.mem = Lists.finish c.A c.t c.scale c.margin c.d c.a c.us c.raw ∧
    (z.mem 41).toNat ≤ 2^(c.a+18*c.d) ∧
    c.plan.free ≤ (z.mem 218).toNat ∧
    (z.mem 218).toNat + (z.mem 41).toNat*c.n ≤ (z.mem 248).toNat ∧
    (z.mem 248).toNat = c.plan.free + cells c.m c.n c.R c.K c.kept.length ∧
    (z.mem 248).toNat ≤ c.plan.free + cells c.m c.n c.R c.K c.R := by
  have addr : z.mem 218 = (c.dest : ℤ) := h.out.address
  have last : z.mem 248 = (c.endAt : ℤ) := h.out.next
  rw [addr,last,h.out.count,Int.toNat_natCast,Int.toNat_natCast,Int.toNat_natCast]
  exact ⟨rfl,rfl,rfl,h.out.dense,h.out.rows,h.out.rows.trans c.result_eq,c.bounded.1,
    c.capacity.1,c.capacity.2.1,c.cursor.1,c.cursor.2.1⟩

theorem output_widths :
    bits (z.mem 41) ≤ c.R.size ∧ bits (z.mem 218) ≤ c.endAt.size ∧
    bits (z.mem 248) = c.endAt.size ∧
    ∀ a ∈ rg (z.mem 218).toNat ((z.mem 41).toNat*c.n),
      bits (z.mem a) ≤ max (FinishRate.rowWidth c.raw) (FinishRate.rowWidth c.us) +
        c.cap.size + 1 := by
  rw [h.out.count,h.readback.2.1,h.readback.2.2.1,Int.toNat_natCast,Int.toNat_natCast]
  refine ⟨Nat.size_le_size (c.lengths.1.trans c.lengths.2),
    Nat.size_le_size ((Nat.le_add_right ..).trans c.capacity.2.1),rfl,?_⟩
  intro a ha
  exact ListReturn.table_width h.out.dense
    (fun l => FinishRate.rowWidth_le.mp c.coords _ (List.get_mem _ l)) ha

end Placed

/-- Direct use of the released ListFuel entry. The exact new frontier
and all of the conclusions of Placed concern the same local return. -/
theorem execute (h : ListFuel.Start c.plan c.A c.t c.us c.raw c.p c.a c.d c.x c.y c.b c.q s)
    (pc : c.pc = s.pc) (here : Guest.Placed H s.pc (ListFuel.program s.pc)) :
    ∃ z k, Placed c H s z k ∧ FlagImage.Local H s z c.price ∧
      Guest.Clean (z.mem 248).toNat z.mem ∧ FlagBank.Before c.plan.free s.mem z.mem := by
  obtain ⟨z,k,r⟩ := placed (of_start h pc) here
  exact ⟨z,k,r,r.localRun,r.clean (c.capacity.1.trans
    ((Nat.le_add_right ..).trans c.capacity.2.1)) h.tail,r.before⟩

#print axioms writeLimit
#print axioms sparse
#print axioms placed
#print axioms Placed.unique
#print axioms Placed.clean
#print axioms Placed.readback
#print axioms Placed.output_widths
#print axioms execute

end CVPRelease.FuelRate
