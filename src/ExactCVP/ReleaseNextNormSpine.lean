import ExactCVP.ReleaseNextNormPayload

/-!
# A uniform physical interface for the finite projection plan

These are one-call results at any member of the computed list. The next
entry is the adjacent member of that same list. A zero lower cut at the
first frame is allowed. There is no recursive RAM driver in this file.
-/

namespace CVPRelease.NextNorm

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPBase (gsLengthSq)
open GramCore (Data Column)
open GramRebase (cache)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction pivots)
open WindowStep (cut Input Room window allowance)
open WarmTargets (PairAt)
open ExpLoop (Exact)
open FasterSVP.GDD26.Lib.Binary (gcdIterations gcdIterations_le_size)

open Spine (Frame Context Fits growth plan Follows)
open WindowStep (inputBits)
open CVPBase (gsLengthSq_nonneg)

variable {m n h a H L : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v : Memory}
  {C : Cache n} {W : Window} {xs : Fin (n-h) → ℚ} {entry z : State} {P : Program}

variable {b : ℕ} {sq : Fin n → ℚ} {f g : Frame n} {initial : ℚ}

/-- The right-hand side of the next call is expressed directly in terms
of the actual returned words, including the offset addition. -/
structure NextEntry (C : Cache n) (b : ℕ) (f g : Frame n) (v : Memory) : Prop where
  edge : Follows f g
  progress : g.remaining < f.remaining
  offset : v 211 + v 51 = (g.start : ℤ)
  flag : v 55 = 0
  positive : 0 < g.variance
  pair : PairAt v 56 g.variance
  value : (v 56 : ℚ) / v 57 = g.variance
  canonical : readPair v = pack g.variance
  fields : bits (v 56) ≤ payloadBits n b ∧ bits (v 57) ≤ payloadBits n b
  startBits : bits (v 211 + v 51) ≤ payloadBits n b
  input : inputBits C (readPair v) ≤ entryBits C b
  working : allowance C g.start (readPair v) ≤ workingBits n (entryBits C b)
  timeSteps : ticks C g.start (readPair v) ≤ stepBudget n (entryBits C b)

/-- The terminal alternative has no next pair, even on a nonempty suffix.
The proper alternative supplies the concrete handoff and strict progress. -/
structure Handoff (sq : Fin n → ℚ) (initial : ℚ) (C : Cache n) (b : ℕ)
    (f : Frame n) (u v : Memory) : Prop where
  ctx : Context sq n f
  output : Payload sq f u v
  current : Fits (payloadBits n b) f.variance
  data : ∀ j, Fits b (f.data sq j)
  windows : ∀ i ≤ Pick.count n,
    Fits (candidateBits n b) (Pick.qSq f.variance n i) ∧
    Fits (candidateBits n b) (Pick.rSq f.variance n i) ∧
    Fits (candidateBits n b) (Pick.wSq f.variance n i)
  fields : ∀ r, 50 ≤ r → r < 50+(payload sq f).length → bits (v r) ≤ payloadBits n b
  next : ∀ q, f.result.variance = some q →
    Fits (payloadBits n b) q ∧ PairAt v 56 q ∧ bits (v 56) ≤ payloadBits n b ∧
      bits (v 57) ≤ payloadBits n b ∧ inputBits C (readPair v) ≤ entryBits C b
  proper : f.finish < n → ∃ before g after, plan sq initial n = before ++ f :: g :: after ∧
    NextEntry C b f g v

theorem handoff (hn : 0 < n) (nonneg : ∀ j, 0 ≤ sq j) (pos : 0 < initial)
    (len : ∀ j, Fits b (sq j)) (seed : Fits b initial) (mem : f ∈ plan sq initial n)
    (out : Output a f.start C p (f.data sq) f.variance u v) :
    Handoff sq initial C b f u v := by
  have tr := Spine.plan_trace (le_refl n) nonneg pos
  have ctx := tr.context f mem
  have result := out.payload ctx
  obtain ⟨data, width, successor, candidates⟩ :=
    Spine.plan_bits (le_refl n) nonneg pos len seed f mem
  refine ⟨ctx, result, width, data, candidates, output_bits ctx out hn successor,
    fun q eq => ?_, fun ht => ?_⟩
  · have pair := (result.proper q eq).2.1
    have fit := successor q eq
    exact ⟨fit, pair, (pair_fits pair fit).1, (pair_fits pair fit).2, read_bound C pair fit⟩
  obtain ⟨pre, g, post, eq, edge⟩ := tr.successor mem ht
  have gmem : g ∈ plan sq initial n := by rw [eq]; simp
  have gc := tr.context g gmem
  obtain ⟨flag, pair, _, _, val⟩ := result.proper g.variance edge.variance
  have fit := successor g.variance edge.variance
  have fields := read_bound C pair fit
  have off : v 211 + v 51 = (g.start : ℤ) := by
    rw [out.input.offset, result.lower, edge.start, Frame.finish, Nat.cast_add]
  have rank := (record_sizes hn (f.data sq) f.variance).2.2.2.2.2
  refine ⟨pre, g, post, eq, edge, edge.rank_drop, off, flag, gc.positive, pair, val,
    pair_eq pair, pair_fits pair fit, ?_, fields, allowance_le fields _, steps_bound fields _⟩
  rw [off]
  exact (Nat.size_le_size gc.bounded).trans (rank.trans (payload_growth hn b))

/-- A proper cut has a live adjacent frame, and the surviving fraction
is bounded using the number of updates so far, even at a zero first cut. -/
theorem indexed_width (nonneg : ∀ j, 0 ≤ sq j) (pos : 0 < initial)
    (len : ∀ j, Fits b (sq j)) (seed : Fits b initial)
    (i : ℕ) (hi : i < (plan sq initial n).length)
    (eq : f = (plan sq initial n)[i]) (out : Output a f.start C p (f.data sq) f.variance u v)
    (ht : f.finish < n) :
    i+1 ≤ n ∧ bits (v 56) ≤ b + (i+1)*growth n ∧ bits (v 57) ≤ b + (i+1)*growth n := by
  subst f
  let fs := plan sq initial n
  have tr := Spine.plan_trace (le_refl n) nonneg pos
  have mem := List.getElem_mem hi
  have ctx := tr.context _ mem
  have next : i+1 < fs.length := by
    by_contra! ge
    obtain ⟨last, endEq, fin, _⟩ := tr.terminal
    have atLast : fs[i] = last := by
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem hi, ← endEq, List.getLast?_eq_getElem?]
      change fs[i]? = fs[fs.length-1]?
      have lastIndex : fs.length - 1 = i := by
        change i+1 ≥ fs.length at ge
        change i < fs.length at hi
        omega
      rw [lastIndex]
    exact ht.ne ((congrArg Frame.finish atLast).trans fin)
  have edge := tr.chain.getElem i next
  have pair := ((out.payload ctx).proper _ edge.variance).2.1
  have width := Spine.variance_bits_at tr len seed (i+1) next
  exact ⟨Nat.le_of_lt_succ (next.trans_le (Spine.length_plan ..).2), pair_fits pair width⟩

/-- One invocation at a reachable canonical input. The window and the
price bound use the same initial width for every member of the plan. -/
theorem reachable (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (high : 257 ≤ a) (pos : 0 < initial)
    (len : ∀ j, Fits b (gsLengthSq A j)) (seed : Fits b initial)
    (mem : f ∈ plan (gsLengthSq A) initial n)
    (x : Input a f.start (cache D X y) (pack f.variance) entry.mem)
    (live : entry.halted = false) :
    let C := cache D X y
    let p := pack f.variance
    let xs := f.data (gsLengthSq A)
    let k := fuel C f.start p xs f.variance
    inputBits C p ≤ entryBits C b ∧
    ∃ z, Handoff (gsLengthSq A) initial C b f entry.mem z.mem ∧
      ∀ P, At P entry.pc (program entry.pc) → ∀ L, entry.pc+191 ≤ L →
        Placed a f.start C p xs f.variance P entry z L ∧
        Budget a f.start C p P entry z k L (entryBits C b) ∧
        (f.finish = n → Untouched P entry k 56 ∧ Untouched P entry k 57) := by
  intro C p xs k
  have nonneg := gsLengthSq_nonneg A
  have ctx := (Spine.plan_trace (le_refl n) nonneg pos).context f mem
  obtain ⟨z, out, go⟩ := placed rep full hn high ctx.bounded ctx.positive
    (fraction_value f.variance) x live
  have pass := handoff hn nonneg pos len seed mem out
  have fit := input_bound C pass.current
  refine ⟨fit, z, pass, fun P code L lim => ?_⟩
  have e := go P code L lim
  refine ⟨e, e.budget _ fit, fun eq => ?_⟩
  have stop := e.output.words.2.1.mp (pass.output.stop.mpr eq)
  exact (e.stopped stop).2.2.2.2

#print axioms handoff
#print axioms indexed_width
#print axioms reachable

end CVPRelease.NextNorm
