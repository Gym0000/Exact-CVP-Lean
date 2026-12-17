import ExactCVP.ReleaseRouteWord
import ExactCVP.ReleaseChronology

/-! # The physical combined key for each remaining path -/
namespace CVPRelease.RouteWord
open CVP CVP.PairStream CVP.IntegerAveraging CVP.BinaryFiber
open RouteKey (vectorKey rowRules residueBits vectorKey_width)
variable {N d m n : ℕ} (M : Maps (15*d) m)
  (order : Fin n ≃ Fin (15*d) ⊕ Fin m)

def number (x : Record N (Vec n)) :=
  let j := x.inner.length
  merge (residueBits j) (route x) (vectorKey M order j x.value)

theorem middle (r a s b : Digit N) (ds es : List (Digit N)) (len : ds.length = es.length)
    (x y : Vec n) :
    number M order ⟨r,a::ds,x⟩ = number M order ⟨s,b::es,y⟩ ↔
      (enter (rowRules M order) r a ds x).1 = (enter (rowRules M order) s b es y).1 := by
  let j := es.length+1
  have hx : Edge.Fits (residueBits j) (vectorKey M order j x) :=
    vectorKey_width M order le_rfl x
  have hy : Edge.Fits (residueBits j) (vectorKey M order j y) :=
    vectorKey_width M order le_rfl y
  simp only [number,route,List.length_cons,len,List.cons_append,
    enter,Prod.mk.injEq,rowRules]
  have tail : ds ++ [r] = es ++ [s] ↔ r = s ∧ ds = es := by
    rw [← List.reverse_inj]
    simp
  rw [collision hx hy,label_eq _ _ (by simp [len]),tail]
  tauto

theorem root (r s : Digit N) (x y : Vec n) :
    number M order ⟨r,[],x⟩ = number M order ⟨s,[],y⟩ ↔
      (direct (rowRules M order) ⟨r,[],x⟩).1 =
        (direct (rowRules M order) ⟨s,[],y⟩).1 := by
  simp only [number,route,List.length_nil,List.nil_append,direct,Prod.mk.injEq,rowRules]
  rw [collision (vectorKey_width M order le_rfl x) (vectorKey_width M order le_rfl y),
    label_eq _ _ rfl]
  simp

theorem forward_route (r a : Digit N) (ds : List (Digit N)) (x y : Vec n) :
    let p := (r,ds,a.1,vectorKey M order (ds.length+1) x)
    let z := forward (rowRules M order) (p,x,y)
    z.value = midpoint x y ∧
      route z = next N (route (Record.mk r (a::ds) x)) ∧ side (route (Record.mk r (a::ds) x)) = a.2 := by
  exact ⟨rfl, (consume a (ds ++ [r])).symm,(split a (ds ++ [r])).2⟩

theorem root_digit (r : Digit N) (x : Vec n) :
    label (route (Record.mk r [] x)) = r.1.val ∧
    side (route (Record.mk r [] x)) = r.2 ∧ next N (route (Record.mk r [] x)) = 0 := by
  have s := split r []
  refine ⟨?_,s.2,consume r []⟩
  change label (code [r]) = _
  rw [s.1, show code ([] : List (Digit N)) = 0 from rfl,Nat.mul_zero,Nat.add_zero]

theorem bound {b : ℕ} (x : Record (Front.groups b) (Vec n)) (h : x.inner.length ≤ b) :
    (number M order x).size ≤ (residueBits x.inner.length+1)*n + (b+1)*(2*(b+1)+1) :=
  merge_bits (vectorKey_width M order le_rfl x.value) (bits x h)

end CVPRelease.RouteWord
