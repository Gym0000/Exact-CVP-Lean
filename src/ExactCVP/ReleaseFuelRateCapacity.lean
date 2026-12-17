import ExactCVP.ReleaseFuelRateWords

/-! # Uniform output capacity, address lengths and additional sparse space -/
namespace CVPRelease.FuelRate

open LinftySVP.Algorithm (Program State run bits space run_add run_one)
open LinftySVP.Layered (AtSteps)
open FinishRate (address size_self size_add size_mul)
open CVP.Parameters (Cost HasRate Schedule Fits)
open LinkRate (const_rate scale_rate mul_zero_rate)
open RSA.RAM.Lib (rg)

variable {c : Call} {w k j : ℕ} {s z v : State} {H : Program}

/-- The instruction and effective data address bounds include the raw
basis read even for a source beyond the output arena. -/
theorem Small.addresses (h : Small c w) :
    c.endAt.size ≤ address w ∧ c.limit.size ≤ address w ∧ (c.pc+790).size ≤ address w := by
  have hm := h.suffix.rows
  have hn := h.suffix.cols
  have m := (size_self c.m).trans hm
  have n := (size_self c.n).trans hn
  have hk : c.K.size ≤ w := h.suffix.moves
  have hr : c.R.size ≤ w := h.suffix.roots
  have hf : c.plan.free.size ≤ w := h.suffix.cursor
  have hp := h.source
  have hc := (Nat.size_le_size (Nat.le_add_right c.pc 107)).trans h.suffix.site
  have endSize := c.cursor.2.2
  unfold FinishRate.cellBits at endSize
  have last : c.endAt.size ≤ address w := by unfold address; omega
  refine ⟨last,?_,?_⟩
  · have := size_mul c.m c.n
    have := size_mul 3 (c.m*c.n)
    have := size_add c.p 2
    have := size_add (c.p+2) (3*(c.m*c.n))
    have : (3:ℕ).size = 2 := rfl
    have : (2:ℕ).size = 2 := rfl
    unfold Call.limit
    rcases max_choice (c.p+2+3*(c.m*c.n)) c.endAt with eq | eq
    · rw [eq]; unfold address; omega
    · rw [eq]; exact last
  · have := size_add c.pc 790
    have : (790:ℕ).size = 10 := rfl
    unfold address
    omega

def writeFactor (w : ℕ) :=
  (425 + 2*w + w*w + w) + (8+3*w) + (1+2*w)

theorem Small.writeLimit_le (h : Small c w) :
    writeLimit c.m c.n c.R c.K ≤ c.weight * writeFactor w := by
  have hr : c.R ≤ c.weight := Nat.le_of_succ_le c.tail.counters.1
  have hk : c.K+1 ≤ c.weight := c.tail.counters.2.1
  have m := h.suffix.rows
  have n := h.suffix.cols
  calc
    _ ≤ (425 + 2*c.n + c.m*c.n + c.m) + c.R*(8+3*c.n) + (c.K+1)*(1+2*c.n) := by
      unfold writeLimit FinishRate.correctionCells
      ring_nf
      omega
    _ ≤ c.weight * (425 + 2*w + w*w + w) + c.weight*(8+3*w) + c.weight*(1+2*w) := by
      apply Nat.add_le_add _ (by gcongr)
      apply Nat.add_le_add _ (by gcongr)
      exact (show 425 + 2*c.n + c.m*c.n + c.m ≤ 425 + 2*w + w*w + w by gcongr).trans
        (Nat.le_mul_of_pos_left _ (by omega))
    _ = _ := by simp only [writeFactor,Nat.mul_add]

def spaceUnit (w : ℕ) := writeFactor w * (address w + (2*wordBits w+1) + 1)

theorem spaceUnit_rate {X : Cost} (h : HasRate X 0) :
    HasRate (fun n L => spaceUnit (X n L)) 0 := by
  have count := (((((const_rate 425).add (scale_rate 2 h)).add (mul_zero_rate h h)).add h).add
    ((const_rate 8).add (scale_rate 3 h))).add ((const_rate 1).add (scale_rate 2 h))
  have data := (scale_rate 2 (wordBits_rate h)).add (const_rate 1)
  have addr := (scale_rate 50 h).add (const_rate 80)
  exact mul_zero_rate count ((addr.add data).add (const_rate 1))

theorem Placed.space_at (h : Placed c H s z k) (sm : Small c w) (cap : c.cap ≤ w)
    (le : j ≤ k) (mem : v ∈ (run H j s).support) :
    space v.mem ≤ space s.mem + c.weight * spaceUnit w := by
  have upper : ∀ a ∈ footprint c, a ≤ c.endAt := by
    obtain ⟨_,_,_,_,p,_⟩ := h.stages
    intro a ha
    by_cases hi : 256 < a
    · exact (p.zone hi ha).2.le
    · have := h.ready.bounds.high
      have := c.capacity
      omega
  have sp := DenomRAM.space_frame (h.writes.frame _ le _ mem) upper
    ((h.write_bound sm cap).changed le mem)
  rw [spaceUnit,← Nat.mul_assoc]
  exact sp.trans (Nat.add_le_add_left (Nat.mul_le_mul
    ((sparse h.ready.positive).trans sm.writeLimit_le)
    (Nat.add_le_add_right (Nat.add_le_add_right sm.addresses.1 _) _)) _)

theorem Placed.peak_at (h : Placed c H s z k) (sm : Small c w) (cap : c.cap ≤ w)
    (le : j ≤ k) (mem : v ∈ (run H j s).support) :
    v.peak ≤ max s.peak (space s.mem + c.weight * spaceUnit w) := by
  induction j generalizing v with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp mem
    exact le_max_left ..
  | succ j ih =>
    have sp := h.space_at sm cap le mem
    rw [run_add] at mem
    obtain ⟨u,hu,hv⟩ := (PMF.mem_support_bind_iff ..).mp mem
    rw [run_one] at hv
    exact (DenomRAM.step_peak hv).trans
      (max_le (ih (Nat.le_of_succ_le le) hu) (sp.trans (le_max_right ..)))

/-- No output measurement occurs in the parameters w or B. -/
structure Return (c : Call) (H : Program) (s z : State) (k w B : ℕ) : Prop where
  path : Placed c H s z k
  price : c.price ≤ B
  fuel : k ≤ B
  time : z.time ≤ s.time+B
  small : Small c w
  cap : c.cap ≤ w
  accesses : AtSteps H k s (Correction.Access c.limit (wordBits w))
  temporaries : GridRAM.WriteBound H s k (2*wordBits w+1)
  addresses : c.limit.size ≤ address w ∧ (s.pc+790).size ≤ address w
  length : bits (z.mem 41) ≤ w
  dest : bits (z.mem 218) ≤ address w
  next : bits (z.mem 248) ≤ address w
  table : ∀ a ∈ rg (z.mem 218).toNat ((z.mem 41).toNat*c.n), bits (z.mem a) ≤ 2*w+1
  count : (footprint c).card ≤ c.weight * writeFactor w
  space : ∀ j ≤ k, ∀ v ∈ (run H j s).support,
    LinftySVP.Algorithm.space v.mem ≤ LinftySVP.Algorithm.space s.mem + c.weight*spaceUnit w ∧
      v.peak ≤ max s.peak (LinftySVP.Algorithm.space s.mem + c.weight*spaceUnit w)

theorem Placed.returned {B : ℕ} (h : Placed c H s z k) (sm : Small c w) (cap : c.cap ≤ w)
    (pay : c.price ≤ B) : Return c H s z k w B := by
  obtain ⟨len,dest,next,table⟩ := h.output_widths
  have a := sm.addresses
  have pc := a.2.2
  rw [h.ready.pc] at pc
  refine ⟨h,pay,(h.price.1.trans h.price.2).trans pay,h.time.trans (Nat.add_le_add_left pay _),
    sm,cap,h.access sm cap,h.write_bound sm cap,⟨a.2.1,pc⟩,len.trans sm.suffix.roots,
    dest.trans a.1,next.trans_le a.1,?_,(sparse h.ready.positive).trans sm.writeLimit_le,
    fun _ le _ mem => ⟨h.space_at sm cap le mem,h.peak_at sm cap le mem⟩⟩
  intro i hi
  apply (table i hi).trans
  rw [← FinishRate.inputWidth_eq]
  have := sm.suffix.coords
  have := (size_self _).trans cap
  omega

/-- Uniform one-call interface for every supported raw realization. -/
theorem single {L P f : ℕ} (data : Issued c L) (load : Loaded c s)
    (here : Guest.Placed H s.pc (ListFuel.program s.pc))
    (pc : c.pc.size ≤ P) (src : c.p.size ≤ P) (base : c.plan.free.size ≤ f) :
    ∃ z k, Return c H s z k (oneBits c.n L c.a c.d P f) (onePrice c.n L c.a c.d P f) := by
  obtain ⟨sm,cap,pay⟩ := data.one pc src base
  obtain ⟨z,k,p⟩ := placed (data.ready load) here
  exact ⟨z,k,p.returned sm cap pay⟩

#print axioms writeFactor
#print axioms spaceUnit
#print axioms Small.addresses
#print axioms spaceUnit_rate
#print axioms Placed.space_at
#print axioms Placed.peak_at
#print axioms Placed.returned
#print axioms single

end CVPRelease.FuelRate
