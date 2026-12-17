import ExactCVP.ReleaseListMeterWire

/-!
# Unreduced requests on the original grid

Every occurrence is charged before the list outcome is known. The two
orientations of a warm request share the raw tolerance and use their own
current query for the cleared columns and cache.
-/

namespace CVPRelease.ListMeter

open CVP.Parameters (Schedule cold hot labels table)
open Spec (Basis Coeff cvpBits)
open RootReturn (Data)
open ActualTags (queries tolerance)
open FuelRate (Site scales query)
open GridSolve (positions decode)
open SpineBudget (basis backwards residual)
open InputBounds (BeforeTables W)
open ForestInput (prefixOf)
open ListSpine (variance desc ceiling)

variable {m n d j L : ℕ} {A B : Basis m n} {t : Fin m → ℚ}
    {q δ v : ℚ} {c : Schedule} {st : CVPBase.LLLState m n}
    {D : Data m n} {u r : Grid.Width}

/-- An accepted position is an occurrence surviving the executable cut. -/
structure Accepted (D : Data m n) (q δ : ℚ) (L : ℕ) : Prop extends Original D q δ L where
  position : q ∈ positions D.A D.d

theorem Accepted.payment (o : Accepted D q δ L) :
    SpineBudget.Payment D.A D.t q D.d D.a (backwards D.A q) :=
  SpineBudget.all_histories _ _ o.input.scale.positive (List.mem_filter.mp o.position).2 _

/-- The six-word record count can use the full saving of the first cut.
The ceiling in the implementation still reserves n growth allowances. -/
theorem Accepted.space (o : Accepted D q δ L) (H g a grow : ℕ) :
    (desc D H g a).frames.reverse = backwards D.A q ∧
    (desc D H g a).frames.length ≤ residual n D.d + 1 ∧
    ceiling D H g a grow - H ≤ descentSpace (residual n D.d) + n*grow := by
  have eq : (desc D H g a).frames.reverse = backwards D.A q := by
    rw [SpineBudget.backwards_eq, ← o.decoded]
    rfl
  have len := o.payment.count.1
  have calls := o.payment.count.2.trans o.payment.saved
  have frames := congrArg List.length eq
  rw [List.length_reverse] at frames
  refine ⟨eq,by omega,?_⟩
  rw [(ceiling_excess D H g a grow).1]
  unfold descentSpace
  omega

/-- Forget the future raw roots of the existing fuel caller. -/
def ofCall (call : FuelRate.Call) : Data call.m call.n :=
  ⟨call.A,call.t,call.us,call.p,call.plan.matrix,call.plan.target,call.plan.moves,
    call.d,call.a,call.x,call.y,call.b,call.q⟩

def direct (site : Site) (A : Basis m n) (t : Fin m → ℚ) (c : Schedule)
    (us : List (Coeff n)) (u : Grid.Width) :=
  request site A t (prefixOf A (cold c n) 4 us) (cold c n) (n-labels c n) u 0 1

def warm (site : Site) (A : Basis m n) (t : Fin m → ℚ) (c : Schedule)
    (us : List (Coeff n)) (u r : Grid.Width) (w : Fin n → Bool) (right : Bool) :=
  request site A (query A t w right) (prefixOf A (hot c n) 4 us) (hot c n) (table n)
    r (labels c n * u.1 : ℕ) u.2

theorem direct_eq (site : Site) (A : Basis m n) (t : Fin m → ℚ) (c : Schedule)
    (us xs : List (Coeff n)) (u : Grid.Width) :
    ofCall (FuelRate.direct site A t c us xs u) = direct site A t c us u := rfl

theorem warm_eq (site : Site) (A : Basis m n) (t : Fin m → ℚ) (c : Schedule)
    (us xs : List (Coeff n)) (u r : Grid.Width) (w : Fin n → Bool) (right : Bool) :
    ofCall (FuelRate.warm site A t c us xs u r w right) = warm site A t c us u r w right := rfl

theorem request_value (site : Site) (A : Basis m n) (t : Fin m → ℚ)
    (us : List (Coeff n)) (d cap : ℕ) (pair : Grid.Width) (num den : ℤ) :
    variance (request site A t us d cap pair num den) = decode pair := by
  change ((pair.1 : ℤ) : ℚ) / ((pair.2 : ℤ) : ℚ) = _
  rw [Int.cast_natCast, Int.cast_natCast, GridSolve.decode_eq]

/-- Valid for every retained square pair, even if a different occurrence
decodes to the same rational. The movement list is arbitrary. -/
theorem direct_raw (before : BeforeTables B t st L j)
    (hu : u ∈ scales st.basis (cold c n)) (site : Site) (us : List (Coeff n)) :
    Accepted (direct site st.basis t c us u) (decode u) 0 L := by
  have pos := FuelRate.position hu
  have tab := before.tables.direct (decode u) (List.mem_filter.mp pos).1
  obtain ⟨x,y,bx,byd,_⟩ := FuelRate.actual_pair before (List.mem_filter.mp hu).1
  refine ⟨⟨tab,request_value ..,?_,⟨x,y,show (0 : ℤ) < 1 by decide⟩,
    ⟨bx,byd,Nat.zero_le _,(show LinftySVP.Algorithm.bits 1 ≤ 1 by decide).trans
      (InputBounds.W_pos L)⟩,Nat.sub_le ..⟩,pos⟩
  change ((0 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) = 0
  rw [Int.cast_zero,zero_div]

/-- This also works with a first scale from the unfiltered grid. In
particular, a vanishing label count leaves the raw divisor in place. -/
theorem warm_raw (before : BeforeTables B t st L j)
    (hu : u ∈ GridRAM.output st.basis) (hr : r ∈ scales st.basis (hot c n))
    (site : Site) (us : List (Coeff n)) (w : Fin n → Bool) (right : Bool) :
    Accepted (warm site st.basis t c us u r w right)
      (decode r) (tolerance c n (decode u)) L := by
  have pos := FuelRate.position hr
  have first : decode u ∈ GridSolve.widths st.basis := List.mem_map.mpr ⟨u,hu,rfl⟩
  have both := before.tables.warm c w (decode u) first (decode r) (List.mem_filter.mp pos).1
  have tab : InputBounds.TableInput st.basis (query st.basis t w right)
      (decode r) (tolerance c n (decode u)) L := by
    cases right
    · exact both.1
    · exact both.2
  obtain ⟨x,y,bx,byd,_⟩ := FuelRate.actual_pair before (List.mem_filter.mp hr).1
  obtain ⟨_,den,_,bd,num⟩ := FuelRate.actual_pair before hu
  exact ⟨⟨tab,request_value ..,FuelRate.margin_eq c n u,
    ⟨x,y,Int.natCast_pos.mpr den⟩,⟨bx,byd,num c,bd⟩,by change table n ≤ n; unfold table; omega⟩,pos⟩

theorem pair_of_position (hq : q ∈ positions A d) :
    ∃ pair ∈ scales A d, decode pair = q := by
  rw [← FuelRate.scales_eq] at hq
  exact List.mem_map.mp hq

/-- A direct position needs no hot position as a witness. -/
theorem replay_direct (ind : LinearIndependent ℚ B.col) (t : Fin m → ℚ) (x : Greedy.Tapes n)
    (hq : q ∈ positions (basis B x) (cold c n)) :
    ∃ u ∈ scales (basis B x) (cold c n), decode u = q ∧
      ∀ site us, Accepted (direct site (basis B x) t c us u) q 0 (cvpBits B t).length := by
  obtain ⟨u,hu,rfl⟩ := pair_of_position hq
  exact ⟨u,hu,rfl,direct_raw (SpineBudget.before ind t x) hu⟩

/-- One pair of physical occurrences serves both shifted targets, at
every tag, relocation and movement prefix after an arbitrary replay. -/
theorem replay_warm (ind : LinearIndependent ℚ B.col) (t : Fin m → ℚ) (x : Greedy.Tapes n)
    (hq : q ∈ positions (basis B x) (cold c n)) (hv : v ∈ positions (basis B x) (hot c n)) :
    ∃ u ∈ scales (basis B x) (cold c n), ∃ r ∈ scales (basis B x) (hot c n),
      decode u = q ∧ decode r = v ∧
      ∀ site us w right, Accepted (warm site (basis B x) t c us u r w right)
        v (tolerance c n q) (cvpBits B t).length := by
  obtain ⟨u,hu,rfl⟩ := pair_of_position hq
  obtain ⟨r,hr,rfl⟩ := pair_of_position hv
  exact ⟨u,hu,r,hr,rfl,rfl,warm_raw (SpineBudget.before ind t x) (List.mem_filter.mp hu).1 hr⟩

/-- The raw margin and the canonical denominator refer to different
inputs. The former is fixed by the cold pair, the latter by the chosen side. -/
theorem warm_fields (site : Site) (A : Basis m n) (t : Fin m → ℚ) (c : Schedule)
    (us : List (Coeff n)) (u r : Grid.Width) (w : Fin n → Bool) (right : Bool) (H g a : ℕ) :
    let D := warm site A t c us u r w right
    D.x = r.1 ∧ D.y = r.2 ∧ D.b = (labels c n * u.1 : ℕ) ∧ D.q = u.2 ∧
    D.moves = site.plan.moves ∧ D.us = prefixOf A (hot c n) 4 us ∧
    D.words[11]? = some (CVPBase.Distance.denominator A (query A t w right) : ℤ) ∧
    (desc D H g a).D = (CVPBase.Distance.denominator A (query A t w right) : ℤ) := by
  intro D
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,congrArg Nat.cast (Twice.inputDen_eq ..)⟩

#print axioms Accepted.payment
#print axioms Accepted.space
#print axioms direct_eq
#print axioms warm_eq
#print axioms request_value
#print axioms direct_raw
#print axioms warm_raw
#print axioms pair_of_position
#print axioms replay_direct
#print axioms replay_warm
#print axioms warm_fields

end CVPRelease.ListMeter
