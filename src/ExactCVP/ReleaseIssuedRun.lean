import ExactCVP.ReleaseIssuedPrice

/-! # A single guest sample and its actual host stopping time -/

namespace CVPRelease.Issued

open LinftySVP.Algorithm (Program State bits WellFormed run)
open LinftySVP.Algorithm.Structured (At)
open ShortBits (cap)
open Spec (Basis svpBits)
open MatVec (Mat)
open Simulation (Mark)
open CVPRelease.Flow (Exit Segment)
open LinftySVP.Algorithm (EveryExecution execute)
open QueryRAM (inputBits)
open scoped ENNReal

variable {m n b q r p T : ℕ} {a e : ℤ} {X : Mat m n} {D : Mat n n}
  {A Q : Basis m n} {H S : Program} {s : State}
variable {μ : PMF (Exit Mark)} {y : Exit Mark}

/-- The host return distribution retains the guest state and the exact
tick count from the start of the wire code. The witness links the two
deterministic returns to exactly one placed service invocation. -/
structure Run (H S : Program) (s : State) (b q r p : ℕ) (e a : ℤ) (X : Mat m n)
    (D : Mat n n) (Q : Basis m n) (T : ℕ) (μ : PMF (Exit Mark)) : Prop where
  layout : Layout b q r p m n
  entry : Entry b q r p e a X D s.mem
  positive : 0 < e
  well : WellFormed s
  live : s.halted = false
  placed : At H s.pc (program s.pc S)
  linked : ∃ u v k ν, Built H S s u v k p q r (inputBits e X D) a Q ∧
    Decode.Run H S (frontier p (svpBits Q).length) p (out p (svpBits Q).length)
      (dst p (svpBits Q).length) n v (svpBits Q) T ν ∧ μ = ν.map (Exit.after (k+12))

/-- Execution bounds suffice even if every response is malformed. -/
theorem total (lay : Layout b q r p m n) (entry : Entry b q r p e a X D s.mem)
    (pos : 0 < e) (rep : QueryRAM.Represents X e A) (hn : 0 < n)
    (fit : n ≤ (svpBits (Rect.computeQuery A D)).length)
    (live : s.halted = false) (well : WellFormed s) (pl : At H s.pc (program s.pc S))
    (bounds : EveryExecution S (svpBits (Rect.computeQuery A D)) (T+1) T T (fun _ => True)) :
    ∃ μ, Run H S s b q r p e a X D (Rect.computeQuery A D) T μ := by
  obtain ⟨u,v,k,h⟩ := build lay entry pos rep hn fit live well pl
  obtain ⟨ν,call⟩ := Decode.total h.site h.ready bounds
  exact ⟨_, lay, entry, pos, well, live, pl, u, v, k, ν, h, call, rfl⟩

namespace Run
variable (h : Run H S s b q r p e a X D Q T μ)
include h

theorem segment :
    Segment H s (ticks m n (inputBits e X D) (svpBits Q).length T) μ := by
  obtain ⟨u,v,k,ν,built,call,rfl⟩ := h.linked
  exact (call.physical.prepend built.law).weaken
    (Nat.add_le_add_right (Nat.add_le_add_right built.wire.steps 12) _)

theorem priced :
    Segment H s (price p s.pc S.length m n (inputBits e X D) (bits a) (svpBits Q).length T) μ :=
  h.segment.weaken (ticks_le_price ..)

theorem exactLaw : μ.map Simulation.result = execute S (svpBits Q) (T+1) := by
  obtain ⟨_,_,_,_,_,call,rfl⟩ := h.linked
  rw [PMF.map_comp]
  exact call.exactLaw

/-- This joint distribution retains all correlations with failed guest states. -/
theorem jointLaw :
    μ.map (fun y => (Simulation.result y,
      Decode.observe n (dst p (svpBits Q).length) y.state.mem)) =
      (execute S (svpBits Q) (T+1)).map
        (fun z => (z, Decode.reply n (cap (svpBits Q).length) z.mem)) := by
  obtain ⟨_,_,_,_,_,call,rfl⟩ := h.linked
  rw [PMF.map_comp]
  exact call.jointLaw

/-- Both rejection and noncanonical accepted values reach the continuation. -/
theorem optional :
    let replies := μ.map (Decode.readExit n (dst p (svpBits Q).length))
    Segment H s (ticks m n (inputBits e X D) (svpBits Q).length T) replies ∧
      replies.map Exit.value = Decode.kernel S (svpBits Q) T n := by
  obtain ⟨_,_,_,_,built,call,rfl⟩ := h.linked
  dsimp only
  rw [PMF.map_comp]
  have first := call.asSegment.1.prepend built.law
  rw [PMF.map_comp] at first
  refine ⟨first.weaken (Nat.add_le_add_right (Nat.add_le_add_right built.wire.steps 12) _), ?_⟩
  rw [PMF.map_comp]
  exact call.replyLaw

theorem bind_kernel {α : Type} (K : Option (Spec.Coeff n) → PMF α) :
    μ.bind (fun y => K (Decode.observe n (dst p (svpBits Q).length) y.state.mem)) =
      (Decode.kernel S (svpBits Q) T n).bind K := by
  rw [← h.optional.2, PMF.bind_map, PMF.bind_map]
  rfl

theorem success (full : LinearIndependent ℚ Q.col)
    (trial : Spec.Trial S (svpBits Q) T (fun _ => True)
      (fun g => ∃ z, Spec.Stores g (Spec.answer z) ∧ Spec.Shortest Q z)) :
    (2 : ℝ≥0∞)/3 ≤ μ.toOuterMeasure {y | Decode.Success Q (dst p (svpBits Q).length) y} := by
  obtain ⟨_,_,_,_,_,call,rfl⟩ := h.linked
  rw [PMF.toOuterMeasure_map_apply]
  exact call.success full trial

/-- The bounds alone imply no success condition. The observation theorem
identifies both branches by the guest's own storage, including sign on zero. -/
theorem observed (hy : y ∈ μ.support) :
    let l := (svpBits Q).length
    Decode.observe n (dst p l) y.state.mem = Decode.reply n (cap l) y.value.guest.mem ∧
    (y.state.mem 2 = 0 ↔ Decode.reply n (cap l) y.value.guest.mem = none) ∧
    (y.state.mem 2 = 1 ↔ Decode.Accepts n (cap l) y.value.guest.mem) ∧
    (∀ z, Decode.observe n (dst p l) y.state.mem = some z ↔
      ∃ fs : List CVPBase.Encoding.Signed,
        Spec.Stores y.value.guest.mem (true :: CVPBase.Encoding.pack fs) ∧
        (true :: CVPBase.Encoding.pack fs).length ≤ cap l ∧
        fs.map CVPBase.Encoding.Signed.integer = List.ofFn z) := by
  obtain ⟨_,_,_,_,built,call,rfl⟩ := h.linked
  obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  refine ⟨call.observed (y := z) hz, call.reject_iff (y := z) hz, (call.reports hz).2, fun _ => ?_⟩
  simp only [Exit.after, call.observed hz]
  exact Decode.reply_some_iff built.ready.pos

/-- A write witness on this very path, measured from the start of the
wire, for every committed word, including prefixes of rejected answers. -/
theorem store_on_path (hy : y ∈ μ.support) (i : ℕ) (hi : i < (y.state.mem 11).toNat) :
    let d := dst p (svpBits Q).length
    ∃ j < y.ticks, ∃ t ∈ (run H j s).support, t.halted = false ∧
      H[t.pc]? = some (.store 7 5) ∧ t.mem 7 = ↑(d+i) ∧
      t.mem 5 = y.state.mem (d+i) ∧ y.state ∈ (run H (y.ticks-j) t).support := by
  obtain ⟨_,_,k,_,built,call,rfl⟩ := h.linked
  obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  obtain ⟨j,lt,t,reach,live,op,addr,val,path⟩ := call.store_on_path hz i hi
  refine ⟨k+12+j, Nat.add_lt_add_left lt _, t, ?_, live, op, addr, val, ?_⟩
  · rw [LinftySVP.Algorithm.run_add, built.law, PMF.pure_bind]
    exact reach
  · simp only [Exit.after, Nat.add_sub_add_left]
    exact path

end Run

#print axioms total
#print axioms Run.optional
#print axioms Run.jointLaw
#print axioms Run.bind_kernel
#print axioms Run.success
#print axioms Run.observed
#print axioms Run.store_on_path

end CVPRelease.Issued
