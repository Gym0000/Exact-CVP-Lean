import ExactCVP.ReleaseSpineRAMRead
import ExactCVP.ReleaseSpineRAMPrices

/-! # Arbitrary live placement, including clock, peak and intermediate memory -/

namespace CVPRelease.SpineRAM

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPBase (gsLengthSq)
open GramCore (Data Column)
open GramRebase (cache)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction)
open WindowStep (Input inputBits)
open NextNorm (pack entryBits payloadBits Handoff FrameCall)
open Spine (Frame plan)

variable {m n a d b j k l L F : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v w : Memory}
  {C : Cache n} {W : Window} {sq : Fin n → ℚ} {f g : Frame n} {fs : List (Frame n)}
  {entry z : State} {P : Program}

open LinftySVP.Algorithm (run_add)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open VarianceRAM (LocalPrefix)
open GaussRAM (PriceTrace)
open NextNorm (Untouched)
variable {states : ℕ → State} {ops : ℕ → Instr}

/-- Caller guarantees at *every* prefix, including both endpoints.
The peak may already have been high before the call. -/
structure Prefix (a d : ℕ) (C : Cache n) (p : Fraction) (l L : ℕ)
    (entry z v : State) : Prop where
  live : v.halted = false
  location : entry.pc ≤ v.pc ∧ v.pc ≤ z.pc
  time : entry.time ≤ v.time ∧ v.time ≤ z.time
  frame : SameOutside (writes d l) entry.mem v.mem
  rank : v.mem 205 = (n : ℤ)
  base : v.mem 210 = (a : ℤ)
  cache : CacheRAM.Materialized a C v.mem
  changed : ∀ r, v.mem r = entry.mem r ∨
    bits (v.mem r) ≤ wordBound n (inputBits C p) (address a d n L)
  space : LinftySVP.Algorithm.space v.mem ≤ LinftySVP.Algorithm.space entry.mem +
    extraSpace n (inputBits C p) (address a d n L)
  peak : v.peak ≤ max entry.peak (LinftySVP.Algorithm.space entry.mem +
    extraSpace n (inputBits C p) (address a d n L))

theorem prefix_resources (lay : Layout a d n) (x : Input a 0 C p entry.mem)
    (hl : l ≤ n+1) (live : z.halted = false) (pos : entry.pc ≤ z.pc)
    (tr : PriceTrace P entry z k states ops)
    (data : LocalPrefix P entry.pc z.pc entry k (workspace a d C p).hi
      ((workspace a d C p).env 0).width)
    (wr : WritePrefix P entry k (writes d l)) (L : ℕ)
    (j : ℕ) (hj : j ≤ k) (v : State) (hv : v ∈ (run P j entry).support) :
    Prefix a d C p l L entry z v := by
  rw [tr.path j hj] at hv
  obtain rfl : v = states j := (PMF.mem_support_pure_iff _ _).mp hv
  let W := workspace a d C p
  let A' := address a d n L
  let B := wordBound n (inputBits C p) A'
  let S := extraSpace n (inputBits C p) A'
  have addr : addressBits W.hi ≤ A' :=
    (Nat.size_le_size (le_max_left _ L)).trans (address_le ..)
  have width : 2*(W.env 0).width + 1 ≤ B :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 2 (env_le a d L C p)) 1
  have small (i) (hi : i ≤ k) (r : ℕ) :
      (states i).mem r = entry.mem r ∨ bits ((states i).mem r) ≤ B :=
    (VarianceRAM.prefix_words tr data rfl i hi r).imp_right fun h => h.trans width
  have sp (i) (hi : i ≤ k) : space (states i).mem ≤ space entry.mem + S := by
    have fr := (wr.frame i hi _ (tr.support hi)).mono (writes_mono d hl)
    have s := DenomRAM.space_frame fr (writes_hi a d n (SpineRAM.width C p)) (small i hi)
    rw [writes_card lay.dest] at s
    exact s.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.add_le_add_right addr B) 1)) _)
  have timeMono : ∀ i t : ℕ, i ≤ t → t ≤ k → (states i).time ≤ (states t).time := by
    intro i t hit ht
    induction hit with
    | refl => exact le_rfl
    | @step t le ih =>
      refine (ih (by omega)).trans ?_
      rw [tr.next t ht]
      exact Nat.le_add_right ..
  have frame := wr.frame j hj _ (tr.support hj)
  have rank := lay.preserved (j := 0) (k := l) (by omega) x frame
  have inside : (states j).halted = false ∧ entry.pc ≤ (states j).pc ∧ (states j).pc ≤ z.pc := by
    rcases hj.eq_or_lt with e | lt
    · rw [e, tr.finish]; exact ⟨live, pos, le_rfl⟩
    obtain ⟨on, lo, hi, _⟩ := data j lt _ (tr.support hj)
    exact ⟨on, lo, hi.le⟩
  refine ⟨inside.1, inside.2,
    ⟨by rw [← tr.start]; exact timeMono 0 j (Nat.zero_le _) hj,
      by rw [← tr.finish]; exact timeMono j k hj le_rfl⟩,
    frame, rank.1, rank.2.1, rank.2.2, small j hj, sp j hj, ?_⟩
  clear hv inside rank frame
  induction j with
  | zero => rw [tr.start]; exact le_max_left ..
  | succ j ih =>
    have step := sp (j+1) hj
    rw [tr.next j hj] at step ⊢
    exact max_le (ih (by omega)) (step.trans (le_max_right ..))

/-- All data below refer to the same entry, return, program and exact step
count. The bound L applies to this fragment, with no bound on host length. -/
structure Placed (a d : ℕ) (sq : Fin n → ℚ) (s : ℚ) (C : Cache n) (p : Fraction)
    (P : Program) (entry z : State) (L : ℕ) : Prop where
  layout : Layout a d n
  value : (p.num : ℚ) / p.den = s
  live : entry.halted = false
  here : At P entry.pc (program entry.pc)
  limit : entry.pc+230 ≤ L
  proof : Complete a d sq s C p entry.mem z.mem
  pc : z.pc = entry.pc+230
  awake : z.halted = false
  span : Span (workspace a d C p) L P entry z (fuel sq s C p)
  timeline : Timeline a d sq s C p P entry L
  stores : WritePrefix P entry (fuel sq s C p) (writes d (plan sq s n).length)
  data : LocalPrefix P entry.pc z.pc entry (fuel sq s C p)
    (workspace a d C p).hi ((workspace a d C p).env 0).width
  prices : Metered P entry z (fuel sq s C p) (address a d n L)
    (wordBound n (inputBits C p) (address a d n L)) (writes d (plan sq s n).length)
  count : fuel sq s C p ≤ steps n (inputBits C p)
  time : z.time ≤ entry.time + timeBound n (inputBits C p) (address a d n L)
  resources : ∀ j ≤ fuel sq s C p, ∀ v ∈ (run P j entry).support,
    Prefix a d C p (plan sq s n).length L entry z v

/-- The return state is chosen before the enclosing program or code limit.
The code can therefore be placed between arbitrary caller fragments. -/
theorem placed (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (lay : Layout a d n) (pos : 0 < s) (val : (p.num : ℚ) / p.den = s)
    (x : Input a 0 (cache D X y) p entry.mem) (ptr : entry.mem 217 = (d : ℤ))
    (live : entry.halted = false) :
    ∃ z, Output a d (gsLengthSq A) s (cache D X y) p z.mem ∧
      ∀ P, At P entry.pc (program entry.pc) → ∀ L, entry.pc+230 ≤ L →
        Placed a d (gsLengthSq A) s (cache D X y) p P entry z L := by
  let C := cache D X y
  let W := workspace a d C p
  obtain ⟨v, h⟩ := complete rep full lay pos val x ptr
  obtain ⟨z, eq, pc, awake, go⟩ := h.path.steps entry rfl
  subst v
  refine ⟨z, h.output, fun P code L lim => ?_⟩
  have span := go P live code L lim
  have wr := h.path.writes P entry rfl live code
  have data := PickScan.local_prefix checked h.path.steps live code
  have small : (lowered text).size ≤ W.hi := by rw [text_size]; have : 256 < W.hi := room ..; omega
  have same : (W.env (lowered text).size).width = (W.env 0).width := by
    simp [Window.env, max_eq_left small]
  change LocalPrefix P entry.pc _ entry _ W.hi (W.env (lowered text).size).width at data
  rw [same, ← pc] at data
  have wide : 2*(W.env 0).width + 1 ≤ wordBound n (inputBits C p) (address a d n L) :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 2 (env_le a d L C p)) 1
  have big : W.hi < 2^address a d n L :=
    (le_max_left _ L).trans_lt (Nat.size_le.mp (address_le ..))
  have prices := metered data span.run wr (h.tests lay.high L P entry rfl live code lim) big wide
  refine ⟨lay, val, live, code, lim, h, pc, awake live, span, h.timeline lay live code lim,
    wr, data, prices, h.bound.trans (ticks_le ..), ?_, ?_⟩
  · exact span.time.trans (Nat.add_le_add_left
      ((Nat.mul_le_mul_left _ h.bound).trans (fee_le ..)) _)
  · obtain ⟨q, ops, tr, _⟩ := prices
    exact prefix_resources lay x (Spine.length_plan ..).2 (awake live)
      (by rw [pc]; exact Nat.le_add_right ..) tr data wr L

theorem Placed.continue_run (e : Placed a d sq s C p P entry z L) (k : ℕ) :
    run P (fuel sq s C p+k) entry = run P k z := by
  rw [run_add, e.span.run, PMF.pure_bind]

theorem Placed.inside (e : Placed a d sq s C p P entry z L)
    (hj : j < fuel sq s C p) {x : State} (hx : x ∈ (run P j entry).support) :
    x.halted = false ∧ entry.pc ≤ x.pc ∧ x.pc < z.pc := by
  obtain ⟨on, lo, hi, _⟩ := e.data j hj _ hx
  exact ⟨on,lo,hi⟩

#print axioms prefix_resources
#print axioms placed
#print axioms Placed.continue_run
#print axioms Placed.inside

end CVPRelease.SpineRAM
