import ExactCVP.ReleasePairEndReturn

/-! # A paid search with a physical return for each supported duration -/
namespace CVPRelease.PairEnd

open LinftySVP.Algorithm (Memory State Program bits run)
open OrientFork (Request read)
open CVPRelease.Flow (Exit)
open FlagImage (Stage)
open CVP.Parameters (Fits Schedule)
open Spec (Coeff)

variable {m n : ℕ} {r : Request m n} {P Z : Program} {s a b : State}
    {T : ℕ → ℕ} {K : ℕ} {ρ δ : ℝ} {μ ν : PMF (Exit (Coeff n))}

def fee (r : Request m n) (u : Memory) := setupFee r u + saveFee r u

def price (r : Request m n) (P Z : Program) (K : ℕ) (s : State) :=
  fee r s.mem + OrientLink.price (nested r) P Z K (s.pc+18)

abbrev Inner (P Z : Program) (T : ℕ → ℕ) (K : ℕ) (r : Request m n) (b : State) :=
  Stage P b (OrientLink.price (nested r) P Z K b.pc) (r.law Z T)
    (OrientLink.Return (nested r) Z b)

structure Closed (P Z : Program) (r : Request m n) (s : State)
    (y z : Exit (Coeff n)) : Prop where
  pop : Step P popOps r.F (bits (s.mem 257)) 257 y.state z.state
  value : z.value = y.value
  ticks : z.ticks = y.ticks + 5
  post : Return r Z s z.value z.state

/-- The selected exit keeps the actual search duration and value. -/
structure Execution (P Z : Program) (T : ℕ → ℕ) (K : ℕ) (r : Request m n)
    (s : State) (μ : PMF (Exit (Coeff n))) : Prop where
  stage : Stage P s (price r P Z K s) (r.law Z T) (Return r Z s) μ
  trace : ∃ a b ν, ∃ (g : Exit (Coeff n) → Exit (Coeff n)), Start P Z r s a b ∧
    Inner P Z T K r b ν ∧ (∀ y ∈ ν.support, Closed P Z r s y (g y)) ∧
    μ = (ν.map g).map (Exit.after 18)

/-- Attach the actual prefix and suffix to a single joint distribution of
search exits. The construction does not choose a new winner or rerun a draw. -/
theorem attach (e : Entry r s.mem) (pre : Start P Z r s a b) (body : Inner P Z T K r b ν) :
    ∃ g : Exit (Coeff n) → Exit (Coeff n),
      (∀ y ∈ ν.support, Closed P Z r s y (g y)) ∧
      Execution P Z T K r s ((ν.map g).map (Exit.after 18)) := by
  have act (y : Exit (Coeff n)) (hy : y ∈ ν.support) : ∃ z, Closed P Z r s y z := by
    obtain ⟨z, last, out⟩ := finish e pre (body.post y hy).1
    exact ⟨⟨y.value, z, y.ticks+5⟩, last, rfl, rfl, out⟩
  obtain ⟨g, close⟩ := Adaptive.select_on ν (Closed P Z r s) act
  have tail : Stage P b (OrientLink.price (nested r) P Z K b.pc + saveFee r s.mem)
      ((r.law Z T).map id) (Return r Z s) (ν.map g) := by
    refine OrientFork.append_map body id g ?_
    intro y hy
    have d := close y hy
    exact ⟨5, five_le r s.mem, d.ticks, d.pop.path.run_eq, d.value, d.post, d.pop.paid.time⟩
  rw [PMF.map_id] at tail
  have h := OrientFork.before tail pre.run_eq (setup_ticks r s.mem) pre.paid.time
  rw [pre.next, ← Nat.add_assoc, Nat.add_right_comm] at h
  exact ⟨g, close, h, a, b, ν, g, pre, body, close, rfl⟩

/-- Direct use of the full placed orientation search. -/
theorem execute (fit : Fits r.c ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ N : ℕ, 2 ≤ N → (T N : ℝ) ≤ K * (N : ℝ) ^ (3 - δ))
    (e : Entry r s.mem) (live : s.halted = false)
    (here : Guest.Placed P s.pc (program s.pc r.c Z)) :
    ∃ μ, Execution P Z T K r s μ := by
  obtain ⟨a,b,pre⟩ := start e (lt_of_lt_of_le (by decide) fit.qmin) live here
  obtain ⟨ν,body,_⟩ := OrientLink.search (r := nested r) fit calls rate pre.raw pre.high
    pre.clean pre.save.path.live pre.here
  obtain ⟨_,_,done⟩ := attach e pre body
  exact ⟨_,done⟩

namespace Execution

variable (h : Execution P Z T K r s μ)
include h

theorem read_law : μ.map (fun e => read n e.state.mem) = r.law Z T := by
  rw [← h.stage.law, PMF.map, PMF.map]
  exact Flow.bind_on fun e he => congrArg PMF.pure (h.stage.post e he).1.read_eq

theorem row_mass (x : Coeff n) :
    (μ.map (fun e => Edge.rowView e.state.mem (e.state.mem 217).toNat n)) x =
      Orient.law r.c r.B r.t r.w r.xs r.ys Z T x := by
  change (μ.map (fun e => read n e.state.mem)) x = _
  rw [h.read_law]
  rfl

theorem resume (N : ℕ) (le : price r P Z K s ≤ N) :
    run P N s = μ.bind (fun e => run P (N-e.ticks) e.state) ∧
    ∀ e ∈ μ.support, e.ticks ≤ price r P Z K s ∧ e.state ∈ (run P e.ticks s).support ∧
      e.state.time ≤ s.time + price r P Z K s ∧ Return r Z s e.value e.state ∧
      read n e.state.mem = e.value :=
  ⟨h.stage.segment.resume N le, fun e he => ⟨h.stage.segment.bounded e he,
    h.stage.segment.physical e he, (h.stage.post e he).2, (h.stage.post e he).1,
    (h.stage.post e he).1.read_eq⟩⟩

/-- Exact, path-dependent clock sum. The two five-step texts are charged
against the memories actually reached at their respective entries. -/
theorem receipt (e : Exit (Coeff n)) (he : e ∈ μ.support) :
    ∃ a b y k, Start P Z r s a b ∧
      y ∈ (run P k b).support ∧ k ≤ OrientLink.price (nested r) P Z K b.pc ∧
      y.time ≤ b.time + OrientLink.price (nested r) P Z K b.pc ∧
      OrientLink.Return (nested r) Z b e.value y ∧
      Step P popOps r.F (bits (s.mem 257)) 257 y e.state ∧
      e.ticks = 18+(k+5) ∧
      e.state.time = s.time + Clear.blockCharge (ops r.c) s.mem +
        Clear.blockCharge pushOps a.mem + (y.time-b.time) + Clear.blockCharge popOps y.mem := by
  obtain ⟨a,b,ν,g,pre,body,close,eq⟩ := h.trace
  rw [eq] at he
  obtain ⟨u,hu,rfl⟩ := (PMF.mem_support_map_iff ..).mp he
  obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
  have d := close v hv
  obtain ⟨out,time⟩ := body.post v hv
  have path := body.segment.physical v hv
  refine ⟨a,b,v.state,v.ticks,pre,path,body.segment.bounded v hv,time,?_,d.pop,
    congrArg (18+·) d.ticks,?_⟩
  · change OrientLink.Return _ _ _ (g v).value _
    rw [d.value]
    exact out
  · change (g v).state.time = _
    have mono := LinkRate.run_time_le path
    rw [d.pop.path.time, ← pre.copy.clock, ← pre.save.path.time, Nat.add_sub_of_le mono]

end Execution

theorem search (fit : Fits r.c ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ N : ℕ, 2 ≤ N → (T N : ℝ) ≤ K * (N : ℝ) ^ (3 - δ))
    (e : Entry r s.mem) (live : s.halted = false)
    (here : Guest.Placed P s.pc (program s.pc r.c Z)) :
    ∃ μ, Stage P s (price r P Z K s)
      (Orient.law r.c r.B r.t r.w r.xs r.ys Z T) (Return r Z s) μ ∧
      μ.map (fun y => read n y.state.mem) = Orient.law r.c r.B r.t r.w r.xs r.ys Z T := by
  obtain ⟨_,h⟩ := execute fit calls rate e live here
  exact ⟨_,h.stage,h.read_law⟩

theorem uniform {c : Schedule} (fit : Fits c ρ δ) (tri : Spec.Triangle Z δ) :
    ∃ T K, 0 < (K : ℕ) ∧ Signed.Calls Z T ∧
      (∀ N : ℕ, 2 ≤ N → ((T N : ℕ) : ℝ) ≤ K * (N : ℝ) ^ (3 - δ)) ∧
      ∀ {m n : ℕ} {r : Request m n} {P : Program} {s : State},
        r.c = c → Entry r s.mem → s.halted = false →
        Guest.Placed P s.pc (program s.pc c Z) →
        ∃ μ, Execution P Z T K r s μ ∧
          μ.map (fun y => read n y.state.mem) = Orient.law c r.B r.t r.w r.xs r.ys Z T := by
  obtain ⟨T,K,pos,rate,calls⟩ := Signed.calls_of_triangle Z tri
  refine ⟨T,K,pos,calls,rate,?_⟩
  intro m n r P s eq e live here
  subst c
  obtain ⟨μ,h⟩ := execute fit calls rate e live here
  exact ⟨μ,h,h.read_law⟩

#print axioms attach
#print axioms execute
#print axioms Execution.read_law
#print axioms Execution.row_mass
#print axioms Execution.resume
#print axioms Execution.receipt
#print axioms search
#print axioms uniform
end CVPRelease.PairEnd
