import ExactCVP.ReleaseNextTurnCode

/-! # Costs, access sets and composition at arbitrary physical PCs -/

namespace CVPRelease.NextTurn

open LinftySVP.Algorithm (Memory Program State bits addressBits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open scoped RSA.Machine.Primitives
open TurnTable (Request)
open Edge (Log)
open GridRAM (PairAt)
open FlagImage (Local)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open TapeRAM (Accesses readsIn)
open Chunks (Follows blockLog)

/-- A capacity for estimating operand sizes. It imposes no zero-tail
or disjointness premise on memory. -/
def window (B : ℕ) : Window := ⟨258, Nat.pow 2 (B+9), 0, by decide⟩

def rate (B : ℕ) := 1 + 3*(B+10) + Nat.pow (B+13) 2
def budget (B k : ℕ) := rate B * k

theorem unit_eq (B : ℕ) : (window B).unit 0 = rate B := by
  rw [Window.unit, price]
  simp only [Window.env, window, Nat.max_zero, Nat.zero_add, rate]
  change 1+3*(2^(B+9) : ℕ).size + ((2^(B+9) : ℕ).size+2+1)^2 = _
  rw [Nat.size_pow]
  rfl

theorem room (B : ℕ) : 256 < (window B).hi :=
  lt_of_lt_of_le (by decide : 256 < 2^9) (Nat.pow_le_pow_right (by decide) (by omega : 9 ≤ B+9))

theorem inside {a B : ℕ} (h : a.size ≤ B+9) : a < (window B).hi :=
  Nat.size_le.mp h

theorem capacity (B : ℕ) : ((window B).env 0).width = B+12 := by
  simp only [Window.env, window, Nat.max_zero, Nat.zero_add]
  change (2^(B+9) : ℕ).size + 2 = _
  rw [Nat.size_pow]

theorem offset {a j B : ℕ} (small : a.size ≤ B) (inc : j ≤ 32) :
    (a+j).size ≤ B+9 := by
  have sj := Nat.size_le_size inc
  rw [show (32:ℕ).size = 6 by decide] at sj
  have := TurnTable.sum_size a j
  omega

/-- A single physical interval. Its length is the length of the exact
opcode observations, including non-access ticks. -/
structure Paid (P : Program) (s t : State) (B : ℕ) (log : Log) (R E : Finset ℕ) : Prop where
  law : run P log.length s = PMF.pure t
  live : t.halted = false
  time : t.time ≤ s.time + budget B log.length
  access : Accesses P s log.length R E
  follows : Follows P s log
  bounds : PrefixBounds P s log.length (window B).hi ((window B).env 0).width
  priced : AtSteps P log.length s (FitsPrice (B+10) (B+12))

variable {P : Program} {s t v : State} {B : ℕ} {l l' : Log} {R R' E E' : Finset ℕ}

namespace Paid

theorem join (a : Paid P s t B l R E) (b : Paid P t v B l' R' E') :
    Paid P s v B (l ++ l') (R ∪ R') (E ∪ E') := by
  constructor
  · rw [List.length_append, run_add, a.law, PMF.pure_bind, b.law]
  · exact b.live
  · rw [List.length_append, budget, Nat.mul_add, ← Nat.add_assoc]
    exact b.time.trans (Nat.add_le_add_right a.time _)
  · rw [List.length_append]
    exact Accesses.join a.law (a.access.mono Finset.subset_union_left Finset.subset_union_left)
      (b.access.mono Finset.subset_union_right Finset.subset_union_right)
  · exact a.follows.append a.law b.follows
  · rw [List.length_append]
    apply a.bounds.append a.law
    intro u hu
    obtain rfl : u = t := (PMF.mem_support_pure_iff ..).mp hu
    exact b.bounds
  · rw [List.length_append]
    exact TapeRAM.atSteps_join a.law a.priced b.priced

theorem mono (a : Paid P s t B l R E) (rd : R ⊆ R') (wr : E ⊆ E') :
    Paid P s t B l R' E' := ⟨a.law,a.live,a.time,a.access.mono rd wr,a.follows,a.bounds,a.priced⟩

theorem localRun (a : Paid P s t B l R E) : Local P s t (budget B l.length) :=
  ⟨⟨_,Nat.le_mul_of_pos_left _ (by unfold rate; omega),a.law⟩,a.time,a.live⟩

theorem writes (a : Paid P s t B l R E) : WritePrefix P s l.length E := a.access.2

theorem frame (a : Paid P s t B l R E) : SameOutside E s.mem t.mem :=
  a.writes.frame _ le_rfl _ (by rw [a.law, PMF.mem_support_pure_iff])

theorem resume (a : Paid P s t B l R E) (fuel : ℕ) :
    run P (l.length+fuel) s = run P fuel t := by rw [run_add,a.law,PMF.pure_bind]

theorem prefix_at (a : Paid P s t B l R E) {j : ℕ} (hj : j ≤ l.length)
    (hv : v ∈ (run P j s).support) :
    v.halted = false ∧ SameOutside E s.mem v.mem ∧ v.time ≤ s.time + budget B l.length := by
  refine ⟨GridRAM.live_prefix a.law a.live hj hv, a.writes.frame j hj v hv, ?_⟩
  obtain ⟨u,hu⟩ := (run P (l.length-j) v).support_nonempty
  have mem : u ∈ (run P l.length s).support := by
    rw [← Nat.add_sub_of_le hj, run_add]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨v,hv,hu⟩
  rw [a.law,PMF.mem_support_pure_iff] at mem
  subst u
  exact (FasterSVP.RAM.run_time_mono _ _ _ _ hu).trans a.time

theorem jump {r dest w : ℕ} (lo : r < 256) (val : s.mem r = (w:ℤ))
    (small : w.size ≤ B+9) (target : dest.size ≤ B+9) (live : s.halted = false)
    (fetch : P[s.pc]? = some (.jmpPos r dest)) :
    ∃ t, Paid P s t B [none] {r} ∅ ∧ t.mem = s.mem ∧
      t.pc = if 0 < w then dest else s.pc+1 := by
  have path := Clear.Path.jump (E:=∅) live fetch val
  refine ⟨testState r dest s, ⟨path.run_eq, path.live, ?_, Accesses.test fetch (by simp),
    Follows.jump fetch, ?_, ?_⟩, rfl, ?_⟩
  · rw [path.time]
    have hr : addressBits r ≤ 8 := Nat.size_le.mpr lo
    change addressBits dest ≤ _ at target
    change addressBits w ≤ _ at small
    simp only [budget, rate, List.length_cons, List.length_nil]
    omega
  · exact LinftySVP.Algorithm.Constructors.ResourceRulesReturning.one _ _ _ _ _ fetch
      (lo.trans (room B))
  · refine TapeRAM.atSteps_one (ok:=FitsPrice (B+10) (B+12)) fetch ?_
    have hr : r.size ≤ 8 := Nat.size_le.mpr lo
    have lr : r < 2^(B+10) := Nat.size_le.mp (by omega)
    have ld : dest < 2^(B+10) := Nat.size_le.mp (by omega)
    have hw : bits (w:ℤ) ≤ B+12 := show w.size ≤ _ by omega
    simp [FitsPrice,pricedAddresses,operands,lr,ld,val,show addressBits w ≤ B+12 from hw]
  · simp only [LinftySVP.Algorithm.Structured.testState_pc,val,Int.natCast_pos]

end Paid

/-- The same memory witness works in the library semantics and at every
placement inside the caller. -/
structure Checked (B : ℕ) (os : Ops) (m u : Memory) (l : Log) (R E : Finset ℕ) : Prop where
  safe : safeBlock (window B) os m
  targets : writesIn E os m
  reads : readsIn R os m
  log : blockLog os m = l
  len : os.length = l.length
  out : evalBlock os m = u

variable {os : Ops} {m u : Memory}

theorem block_size (ops : Ops) : (lowered (block ops)).size = ops.length := by
  induction ops with
  | nil => rfl
  | cons o ops ih =>
    change 1 + (lowered (block ops)).size = ops.length + 1
    omega

theorem no_coin (safe : safeBlock (window B) os m) :
    ∀ op ∈ os, ∀ a, op.lower bank 0 ≠ .fairBit a := by
  induction os generalizing m with
  | nil => simp
  | cons o os ih =>
    intro op hop
    rcases List.mem_cons.mp hop with rfl | hm
    · exact safe.1
    · exact ih safe.2.2 op hm

theorem block_price (safe : safeBlock (window B) os s.mem) (live : s.halted = false)
    (site : At P s.pc (image os s.pc)) : AtSteps P os.length s (FitsPrice (B+10) (B+12)) := by
  induction os generalizing s with
  | nil => intro j hj; exact (Nat.not_lt_zero j hj).elim
  | cons o os ih =>
    let c := Deterministic.atom ctl (o.lower bank 0) safe.1
    have step : run P 1 s = PMF.pure (c.result s) := c.correct P s live site.first
    have hit : P[s.pc]? = some (o.lower bank 0).instruction := by
      exact site.first 0 (Nat.lt_succ_self 0)
    have fit := (op_bounds safe.2.1 0).2
    have bound : addressBits (max (window B).hi 0) = B+10 := by
      rw [Nat.max_zero]
      change (2^(B+9) : ℕ).size = _
      rw [Nat.size_pow]
    rw [bound,capacity] at fit
    rw [List.length_cons,Nat.add_comm]
    exact TapeRAM.atSteps_join step (TapeRAM.atSteps_one hit fit)
      (ih (s:=c.result s) safe.2.2 (c.result_running s live) site.second)

namespace Checked

theorem exactRun (h : Checked B os m u l R E) :
    Edge.ExactRun (window B) (block os) m u l.length E := by
  rw [← h.out, ← h.len]
  exact Edge.ExactRun.ofBlock _ h.safe h.targets

theorem library (h : Checked B os m u l R E) :
    Runs (window B) (block os) m l.length E (fun z => z = u) ∧
    PrefixIn (block os) m l.length E ∧ SameOutside E m u :=
  ⟨h.exactRun.runs rfl, h.exactRun.writes, h.exactRun.frame⟩

theorem place (h : Checked B os s.mem u l R E) (live : s.halted = false)
    (site : At P s.pc (image os s.pc)) :
    ∃ t, Paid P s t B l R E ∧ t.mem = u ∧ t.pc = s.pc+l.length ∧
      t.time = s.time + Clear.blockCharge os s.mem := by
  obtain ⟨t, mem, pc, alive, spans⟩ := Steps.block os h.safe s rfl
  have law := (spans P live site _ le_rfl).run
  have clock := Clear.block_time h.safe live site law
  have fee := WalkAdvance.charge_bound h.safe
  have rd := TapeRAM.block_reads h.safe h.reads live site
  have bounds := WalkAdvance.block_prefix h.safe live site
  have obs := Chunks.follows_block os (no_coin h.safe) live site
  have priced := block_price h.safe live site
  rw [h.log] at obs
  rw [unit_eq] at fee
  rw [h.len] at law fee rd bounds priced
  rw [block_size,h.len] at pc
  exact ⟨t,⟨law,alive live,clock.le.trans (Nat.add_le_add_left fee _),
    ⟨rd,h.exactRun.writes P s rfl live site⟩,obs,bounds,priced⟩,mem.trans h.out,pc,clock⟩

end Checked

#print axioms budget
#print axioms window
#print axioms Paid.jump
#print axioms Paid.join
#print axioms Checked.place
#print axioms Checked.library

end CVPRelease.NextTurn
