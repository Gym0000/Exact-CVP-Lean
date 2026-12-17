import ExactCVP.ReleaseOrientForkEmpty

/-! # Uniform rate, physical decoding and the actual tested budget -/

namespace CVPRelease.OrientFork

open LinftySVP.Algorithm (Memory Program State run bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment SameOutside Op testState testState_pc transfer
  transfer_pc transfer_mem)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot)
open Spec (Basis Coeff)
open Edge (Fits RowAt TableAt ExactRun rowView)

variable {m n : ℕ}

open CVPRelease.Flow (Exit Segment)
open FlagImage (Stage)
variable {r : Request m n} {k L pc : ℕ} {body : Text} {P Z : Program} {T : ℕ → ℕ}
  {s z y : State}

variable {cap : Caps} {ν : PMF (Exit (Replies n))} {μ : PMF (Exit (Coeff n))}

namespace Request

/-- Combined bit length used for a uniform bound. Width k covers only
the source coefficients. Word 123 is copied and its bit length is paid. -/
def widths (r : Request m n) (k L : ℕ) :=
  (Spec.cvpBits r.B r.t).length + k + r.c.q.size + r.c.h.size +
    r.u.size + r.v.size + r.F.size + L.size

end Request

/-- One polynomial for every basis, target, tape, pair of lists, input
layout, instruction placement and choice of dense code. -/
def polynomial (m n B : ℕ) :=
  (1 + 3*(B + 2*n + 4) + (11*B + 3*n + 32)^2) * (5*n+41+64*(m+1)*(n+1))

theorem uniform_poly {B : ℕ} (h : r.widths k L ≤ B) :
    r.poly k L ≤ polynomial m n B := by
  unfold Request.widths at h
  unfold Request.poly Request.unitLimit Request.wordLimit Request.addressLimit polynomial
  exact Nat.mul_le_mul_right _ (Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) 2))

theorem SparseReturn.uniform (a : SparseReturn r body k L P s y) {B : ℕ}
    (h : r.widths k L ≤ B) :
    r.sparseTicks ≤ (r.u*r.v+1)*polynomial m n B ∧
    y.time ≤ s.time + (r.u*r.v+1)*polynomial m n B ∧
    y.time ≤ s.time + (2^(n-hot r.c n)+1)*polynomial m n B := by
  have poly := uniform_poly h
  exact ⟨(a.paid.ticks (r.sparse_charge k L)).trans (Nat.mul_le_mul_left _ poly),
    a.clock.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ poly) _),
    a.clock.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ poly) _)⟩

theorem Routed.tested_budget (h : Routed r body k L P s z) (on : 0 < z.mem 210)
    (c : Call r body k L cap Z T P s μ) {e : Exit (Coeff n)} (he : e ∈ μ.support) :
    r.u*r.v ≤ (z.mem 211).toNat ∧ (z.mem 211).toNat = 2^(n-hot r.c n) ∧
    e.ticks = r.sparseTicks ∧
    e.state.time ≤ s.time + (r.u*r.v+1)*polynomial m n (r.widths k L) ∧
    e.state.time ≤ s.time + ((z.mem 211).toNat+1)*polynomial m n (r.widths k L) := by
  have small := h.tested.on.mp on
  obtain ⟨ticks, ret⟩ := c.exactSparse small e he
  rw [h.tested.decision.2.1, Int.toNat_natCast]
  exact ⟨small, rfl, ticks, (ret.uniform le_rfl).2⟩

theorem Resident.endpoints {F : ℕ} {a : Coeff n} {v : Memory} (h : Resident F a v) :
    let p := (v 217).toNat
    let t := (v 225).toNat
    v 217 = (p : ℤ) ∧ v 225 = (t : ℤ) ∧ 258 ≤ p ∧ F ≤ t ∧ p+n ≤ t ∧
    RowAt v p a ∧ Guest.Clean t v := by
  obtain ⟨p, t, ptr, top, rest⟩ := h.pointer
  dsimp only
  rw [ptr, top, Int.toNat_natCast, Int.toNat_natCast]
  exact ⟨rfl, rfl, rest⟩

/-- No ambiguity between a true empty product and a winning occurrence
with index zero. On nonempty input, equal original scores retain the
earlier occurrence even when two values coincide. -/
theorem Searched.cases {v : Memory} (h : Searched r v) :
    let rows := Orient.pairSums (ActualTags.bitLift r.w) r.xs r.ys
    v 215 = (r.count : ℤ) ∧
    ((r.count = 0 ∧ read n v = 0 ∧ v 33 = 0 ∧ v 220 = 0) ∨
      (0 < r.count ∧ ∃ i : ℕ, v 33 = (i : ℤ) ∧ rows[i]? = some (read n v) ∧
        v 220 = CVPBase.Distance.key r.B r.t (read n v) ∧
        ∀ j x, rows[j]? = some x →
          CVPBase.Distance.squared r.B r.t (read n v) ≤ CVPBase.Distance.squared r.B r.t x ∧
          (CVPBase.Distance.squared r.B r.t (read n v) =
            CVPBase.Distance.squared r.B r.t x → i ≤ j))) := by
  intro rows
  refine ⟨h.result.integer.count, ?_⟩
  rcases Nat.eq_zero_or_pos r.count with empty | pos
  · obtain ⟨zero, idx, score⟩ := h.result.empty empty
    left
    rw [read, h.ptrs.answer, Int.toNat_natCast]
    exact ⟨empty, funext zero, idx, score⟩
  · obtain ⟨i, idx, score, _, _, mem, best⟩ := h.result.first pos
    rw [h.read_eq]
    exact .inr ⟨pos, i, idx, mem, score, best⟩

/-- Keep the charge and the exact chronologically selected coefficient
in the caller's continuation. The remaining time is the actual remaining
instruction budget on each joint outcome. -/
theorem Call.resume (c : Call r body k L cap Z T P s μ) (N : ℕ)
    (le : r.cost k L cap ≤ N) :
    run P N s = μ.bind (fun e => run P (N-e.ticks) e.state) ∧
      ∀ e ∈ μ.support, e.ticks ≤ r.cost k L cap ∧
        e.state ∈ (run P e.ticks s).support ∧ e.state.time ≤ s.time + r.cost k L cap ∧
        read n e.state.mem = e.value ∧ (LinftySVP.Algorithm.WellFormed s →
          LinftySVP.Algorithm.WellFormed e.state) := by
  refine ⟨c.stage.segment.resume N le, fun e he => ?_⟩
  have hit := c.stage.segment.physical _ he
  obtain ⟨post, elapsed⟩ := c.stage.post e he
  exact ⟨c.stage.segment.bounded _ he, hit, elapsed, post.resident.read_eq,
    fun well => Verdict.run_wellFormed P _ well hit⟩

#print axioms polynomial
#print axioms uniform_poly
#print axioms SparseReturn.uniform
#print axioms Routed.tested_budget
#print axioms Searched.cases
#print axioms Call.resume

end CVPRelease.OrientFork

