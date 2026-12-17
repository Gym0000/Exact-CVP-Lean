import ExactCVP.ReleaseRoundArenaRun

/-!
# Using the grants at the returned list ports and the orientation site

The two occurrences of the hot builder may have different placements,
durations, outputs and publication registers. After either occurrence
all subsequent bounds are on the returned memory of that occurrence.
-/
namespace CVPRelease.RoundArena

open LinftySVP.Algorithm (Program State bits)
open RoundImage (Core)
open Spec (Coeff cvpBits)
open CVPRelease.Flow (Exit)
open CVP.Parameters (Fits)
open OrientFork (Request)

variable {m n L F g h i j K : ℕ} {p : Plan} {r : Core m n} {rs : List TurnTable.Request}
    {q : Request m n} {P Z : Program} {s y : State} {row : Coeff n}
    {T : ℕ → ℕ} {ρ δ : ℝ} {α β : Type} {μ : PMF (Exit α)} {ν : PMF (Exit β)}

/-- The spatial part of a single list contract, applicable at any
incoming address. There is no incoming width or price argument. -/
def Returns (start increment port : ℕ) (μ : PMF (Exit α)) : Prop :=
  ∀ e ∈ μ.support, ∃ free : ℕ, e.state.mem port = (free:ℤ) ∧ Advances start increment free

theorem Cold.output (w : Cold p L r rs F) (grant : Returns (F+38) (p.cold n L) i μ)
    (e : Exit α) (he : e ∈ μ.support) :
    bits (e.state.mem i) ≤ p.width r.c n L ∧
    Inside p L r rs F r.growth.direct (e.state.mem i).toNat := by
  obtain ⟨free,ptr,move⟩ := grant e he
  have atEnd := w.reached move
  exact ⟨(atEnd.port ptr).2,by rw [ptr,Int.toNat_natCast]; exact atEnd⟩

theorem Warm.first_output (w : Warm p L r rs F)
    (grant : Returns (firstBase F m n) (p.hot n L) i μ)
    (e : Exit α) (he : e ∈ μ.support) :
    bits (e.state.mem i) ≤ p.width r.c n L ∧ Second p L r rs F (e.state.mem i).toNat := by
  obtain ⟨free,ptr,move⟩ := grant e he
  have next := w.second free move
  exact ⟨(next.reached.port ptr).2,by rw [ptr,Int.toNat_natCast]; exact next⟩

theorem Second.output (w : Second p L r rs F g)
    (grant : Returns (secondBase g) (p.hot n L) j ν)
    (e : Exit β) (he : e ∈ ν.support) :
    bits (e.state.mem j) ≤ p.width r.c n L ∧ Final p L r rs F (e.state.mem j).toNat := by
  obtain ⟨free,ptr,move⟩ := grant e he
  have last := w.finish free move
  exact ⟨(last.reached.port ptr).2,by rw [ptr,Int.toNat_natCast]; exact last⟩

/-- A dependent second distribution can be chosen after observing the
whole first exit. The second publication may overwrite the first port. -/
theorem Warm.both (w : Warm p L r rs F) (next : Exit α → PMF (Exit β))
    (first : Returns (firstBase F m n) (p.hot n L) i μ)
    (second : ∀ e ∈ μ.support, Returns (secondBase (e.state.mem i).toNat) (p.hot n L) j (next e))
    (e : Exit α) (he : e ∈ μ.support) (v : Exit β) (hv : v ∈ (next e).support) :
    let g := (e.state.mem i).toNat
    let h := (v.state.mem j).toNat
    bits (e.state.mem i) ≤ p.width r.c n L ∧ bits (v.state.mem j) ≤ p.width r.c n L ∧
    Second p L r rs F g ∧ Final p L r rs F h ∧
    ∀ q : Request m n, Advances h guard q.F → Data p L r q →
      Search p L r rs F h q := by
  obtain ⟨one,mid⟩ := w.first_output first e he
  obtain ⟨two,last⟩ := mid.output (second e he) v hv
  exact ⟨one,two,mid,last,fun _ pad data => last.search pad data.inputs⟩

/-- The length hypotheses can also be discharged directly on the two
supported warm outputs, without assumptions on their relative lengths. -/
theorem data_of_lists {u v : ℚ} {us : List (Coeff n)}
    (wire : (cvpBits r.B r.t).length ≤ p.B n L) (basis : q.B = r.B) (target : q.t = r.t)
    (digits : OrientFork.Width q (p.B n L))
    (left : q.xs ∈ (CVPRelease.Warm.make r.B u v us RecPlan.fair r.c
      (ActualTags.queries r.B r.t q.w).1).support)
    (right : q.ys ∈ (CVPRelease.Warm.make r.B u v us RecPlan.fair r.c
      (ActualTags.queries r.B r.t q.w).2).support) :
    Data p L r q :=
  data_of_score wire basis target digits.left digits.right
    (JoinEnvelope.warm_length left L) (JoinEnvelope.warm_length right L)

namespace Search
variable (w : Search p L r rs F h q)
include w

/-- Supply exactly the data field of RoundImage.Back from an orientation
return. The actual core built by model has the required extra three bits. -/
theorem back_data (wide : p.B n L + 3 ≤ r.width) (out : OrientLink.Return q Z s row y) :
    ∃ a G : ℕ, y.mem 217 = (a:ℤ) ∧ y.mem 225 = (G:ℤ) ∧ F ≤ G ∧ G ≤ F+r.growth.trial ∧
      Guest.Clean G y.mem ∧ GroupWinner.Resident G r.width y.mem (a,row) := by
  have cur := (w.returned out).1
  have lo := cur.high.trans cur.start
  have ptr := out.ptr
  have digits := w.inputs.digits
  exact ⟨(y.mem 217).toNat,(y.mem 225).toNat,by omega,by omega,cur.start,cur.stop,out.clean,
    out.ptr,out.room,out.row,fun i => (out.fit i).trans (by omega)⟩

/-- Actual addresses at the placed linked search, including the new
publication in 225 on every supported exit of either arm. -/
theorem placed (fit : Fits r.c ρ δ) (eq : q.c = r.c) (calls : Signed.Calls Z T)
    (rate : ∀ N : ℕ, 2 ≤ N → (T N : ℝ) ≤ K * (N : ℝ) ^ (3 - δ))
    (entry : OrientRate.Entry q P Z s) :
    bits (s.mem 129) ≤ p.width r.c n L ∧
    ∃ μ, FlagImage.Stage P s (OrientLink.price q P Z K s.pc)
      (Orient.law q.c q.B q.t q.w q.xs q.ys Z T) (OrientLink.Return q Z s) μ ∧
      ∀ e ∈ μ.support, Inside p L r rs F r.growth.trial (e.state.mem 225).toNat ∧
        bits (e.state.mem 225) ≤ p.width r.c n L ∧ bits (e.state.mem 217) ≤ p.width r.c n L := by
  obtain ⟨μ,stage,_⟩ := OrientLink.search (r := q) (by rw [eq]; exact fit) calls rate
    entry.raw entry.high entry.clean entry.live entry.placed
  refine ⟨(w.entry.port entry.raw.regs.free).2,μ,stage,?_⟩
  intro e he
  have out := (stage.post e he).1
  obtain ⟨cur,_,rowBits,_⟩ := w.returned out
  have free := cur.high.trans cur.start
  have rowHi := out.ptr
  have toBits (z : ℤ) (hz : 265 ≤ z.toNat) : bits z = z.toNat.size := by
    rw [← Setup.bits_nat]
    exact congrArg bits (by omega)
  rw [toBits _ free,toBits _ rowHi]
  exact ⟨cur,cur.bits,rowBits⟩

end Search

#print axioms Cold.output
#print axioms Warm.both
#print axioms data_of_lists
#print axioms Search.back_data
#print axioms OrientLink.program
#print axioms Search.placed

end CVPRelease.RoundArena
