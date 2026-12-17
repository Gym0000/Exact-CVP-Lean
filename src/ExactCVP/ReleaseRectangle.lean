import ExactCVP.ReleaseRectangleStep

/-!
# One rectangle on the actual randomized RAM

The caller supplies the three integer tables, their dimensions, block side
and a clean allocation frontier. No padded tables, signed edges, active
block identifiers, clocks, nor scores are supplied. The returned registers
142–144 select genuine original rows, also in the all-failure case. The
final frontier in 111 allows consecutive invocations in one caller.
-/
namespace CVPRelease.Rectangle
open LinftySVP.Algorithm (Program State Memory WellFormed)
open CVP.Parameters
open CVP.Checks.AVW.Vectors (TripleIndex)
open CVPRelease.ScheduleRAM
open Adaptive (Charge)
open FullTile (Locations)
open CVPRelease.Flow

variable {a b c d n N w K B : ℕ} {J : Split.IntInput a b c d} {l : Locations}
    {H Z : Program} {T : ℕ → ℕ} {ρ δ : ℝ} {plan : Schedule} {s : State}

def ticks (plan : Schedule) (K w n d B pc len a b c : ℕ) :=
  24 + ((Split.schedule a b c (2^block n)).length *
    (turnPrice plan K w n d B (pc+24) len a b c).ticks + 6)

def price (plan : Schedule) (K w n d B pc : ℕ) (Z : Program) (a b c : ℕ) (l : Locations) :=
  (budget 24 (prologueWidth l a b c d (2^block n))).time +
    ((Split.schedule a b c (2^block n)).length *
      (turnPrice plan K w n d B (pc+24) Z.length a b c).time +
      (Incumbent.finishBudget (stop (pc+24) Z)).time)

structure Start (l : Locations) (J : Split.IntInput a b c d) (N w B : ℕ) (s : State) : Prop where
  descriptors : Inputs l a b c d N s.mem
  sources : Sources l J s.mem
  rows : FullTile.Bounds w J
  sizes : FullTile.Sizes a b c l.pad N d B
  live : s.halted = false
  well : WellFormed s

structure Result (Z : Program) (l : Locations) (J : Split.IntInput a b c d)
    (N w : ℕ) (s : State) (y : Exit (TripleIndex a b c)) : Prop where
  pc : y.state.pc = s.pc + (program s.pc Z).length
  live : y.state.halted = false
  well : WellFormed y.state
  exhausted : y.state.mem 150 = 0
  frontier : ∃ p : ℕ, y.state.mem 111 = (p : ℤ) ∧ l.pad ≤ p ∧ p ≤ Arena.maximum l a b c N d w ∧
    Sources (Arena.atOffset l p) J y.state.mem
  prior : ∀ j, 257 ≤ j → j < l.pad → y.state.mem j = s.mem j
  selected : Incumbent.TripleAt y.value y.state.mem
  flag : (y.state.mem 141 = 0 ∧ y.value = Incumbent.fallback J) ∨
    (y.state.mem 141 = 1 ∧ y.state.mem 145 = J.cost y.value)

structure Complete (H Z : Program) (T : ℕ → ℕ) (plan : Schedule) (K n w B : ℕ)
    (l : Locations) (J : Split.IntInput a b c d) (s : State)
    (μ : PMF (Exit (TripleIndex a b c))) : Prop where
  physical : Segment H s (ticks plan K w n d B s.pc Z.length a b c) μ
  law : μ.map Exit.value = (J.search (Nat.two_pow_pos (block n))).law Z T
  valid : ∀ y ∈ μ.support, Result Z l J (2^block n) w s y ∧
    y.state.time ≤ s.time + price plan K w n d B s.pc Z a b c l ∧
    y.state.peak ≤ s.peak + 2*(y.state.time-s.time)

theorem result {cap : Charge} {t : State} {pos : 0 < N} {y : Exit (TripleIndex a b c)}
    (h : End H Z T J pos cap (ready (s.pc+24) Z l J N w s.mem) (stop (s.pc+24) Z) t y) :
    Result Z l J N w s (Exit.after 24 y) := by
  obtain ⟨x,fee,_,⟨_,rem,⟨i,p,r⟩,_⟩,mv,res,_,eq⟩ := h.traced
  have keep (j : ℕ) (hj : 256 < j) : y.state.mem j = x.state.mem j :=
    mv.frame j (by rw [Incumbent.mem_extract]; omega)
  have endFlag : x.state.mem 150 = 0 := by simpa only [List.length_nil, Nat.cast_zero] using rem.length
  have le : i ≤ a*b*c := r.cur.cur.le.trans
    ((count_eq a b c N).le.trans (Arena.count J pos))
  have bound : p ≤ Arena.maximum l a b c N d w :=
    r.high.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)
  refine ⟨?_,res.live,mv.well r.well,?_,⟨p,?_,r.low,bound,r.data.keep keep⟩,
    fun j lo hi => (keep j lo).trans (r.prior j lo hi),h.stored,?_⟩
  · change y.state.pc = _
    rw [res.next,length,stop]; omega
  · exact (mv.frame 150 (by decide)).trans endFlag
  · exact (mv.frame 111 (by decide)).trans r.cur.input.pad
  · have choice : y.value = (Split.best J.cost x.value).getD (Incumbent.fallback J) := eq
    change (y.state.mem 141 = 0 ∧ y.value = _) ∨ (y.state.mem 141 = 1 ∧ y.state.mem 145 = J.cost y.value)
    rw [choice]
    cases hb : Split.best J.cost x.value with
    | none => exact .inl ⟨res.result.usedFallback.mpr hb,rfl⟩
    | some v =>
      have present := res.result.found.mpr (by rw [hb]; rfl)
      have key := res.result.key present
      rw [hb] at key
      exact .inr ⟨present,key⟩

theorem execute (fit : Fits plan ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (h : Start l J (2^block n) w B s)
    (here : Guest.Placed H s.pc (program s.pc Z)) :
    ∃ μ, Complete H Z T plan K n w B l J s μ := by
  have pos := Nat.two_pow_pos (block n)
  have shape : Positive a b c (2^block n) := ⟨J.ha,J.hb,J.hc,pos⟩
  unfold program at here
  have front := Compile.placed_left here
  have body := Compile.placed_right here
  rw [show prologueCode.length = 24 from rfl] at body
  rw [← prologue_image s.pc] at front
  obtain ⟨t,mv,st⟩ := prologue_placed shape h.descriptors h.live front
  have keep (j : ℕ) (hj : 256 < j) : t.mem j = s.mem j :=
    mv.frame _ (by rw [mem_prologueWrites]; omega)
  have initial : ready (s.pc+24) Z l J (2^block n) w s.mem (Split.schedule a b c (2^block n)) t :=
    ⟨by rw [entry,← count_eq,ite_eq_right shape.count_pos.ne']; exact mv.next,st.full,
      ⟨0,l.pad,st.cursor,h.sources.keep keep,le_rfl,Nat.le_add_right ..,
        fun j lo _ => keep j lo,mv.live,mv.move.well h.well⟩,⟨none,st.empty⟩⟩
  have atSites := sites body
  obtain ⟨ν,seg,law,valid⟩ := finish (step fit calls rate pos h.rows h.sizes atSites s.mem)
    initial st.empty (fun _ r => last r) atSites.extract
  have run := seg.prepend mv.run_eq
  refine ⟨_,run,?_,?_⟩
  · rw [PMF.map_comp]; exact law
  · intro y hy
    have peak := LinftySVP.Algorithm.peak_le_initial_plus_twice_elapsed H _ s y.state h.well
      (run.physical y hy)
    obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    have e := valid v hv
    exact ⟨result e,(e.time.trans (Nat.add_le_add_right mv.paid _)).trans_eq
      (Nat.add_assoc ..),peak⟩

def read (m : Memory) : ℕ × ℕ × ℕ := ((m 142).toNat,(m 143).toNat,(m 144).toNat)
def indices (x : TripleIndex a b c) : ℕ × ℕ × ℕ := (x.1.val,x.2.1.val,x.2.2.val)

theorem observed {μ} (h : Complete H Z T plan K n w B l J s μ) :
    μ.map (fun y => read y.state.mem) =
      ((J.search (Nat.two_pow_pos (block n))).law Z T).map indices := by
  rw [← h.law,PMF.map_comp]
  apply Repeat.map_on
  intro y hy
  have out := (h.valid y hy).1.selected
  change read y.state.mem = indices y.value
  simp only [read,out.x,out.y,out.z,Int.toNat_natCast,indices]

#print axioms read
#print axioms indices
#print axioms execute
#print axioms observed
end CVPRelease.Rectangle
