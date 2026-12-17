import ExactCVP.ReleaseRoundArenaSearch

/-!
# Addresses at the real cached setup

The source is a permanent part of the old high prefix. Reconstruct the
entry after the outer push using only the three fixed header registers,
the wire, and the new free port. In particular 257 may change in a push.
-/
namespace CVPRelease.RoundArena

open RoundImage (Core Begin)
open Spec (Basis Coeff cvpBits)
open LinftySVP.Algorithm (Program State Memory bits)
open RSA.RAM.Lib (WordsAt)
open WarmClear (leftBase rightBase)
open WarmClear.Caches (leftCache rightCache)
open HotSetup (shift)

variable {m n L d F f a b i : ℕ} {p : Plan} {r : Core m n}
    {rs : List TurnTable.Request} {x : Option (Coeff n)} {s z : State} {P : Program}
    {u v : Memory} {A : Basis m n} {t : Fin m → ℚ} {w : TapeRAM.Tape n}

/-- A saved wire includes its two headers, even at zero dimensions. -/
structure WireAt (a F : ℕ) (A : Basis m n) (t : Fin m → ℚ) (u : Memory) : Prop where
  high : 265 ≤ a
  endAt : a + Input.fieldCount m n ≤ F
  base : u 239 = (a:ℤ)
  cols : u 240 = (n:ℤ)
  rows : u 241 = (m:ℤ)
  words : WordsAt u a (Input.fields A t)

theorem WireAt.keep (src : WireAt a f A t u) (le : f ≤ F)
    (regs : ∀ i, 239 ≤ i → i ≤ 241 → v i = u i)
    (high : ∀ i, 265 ≤ i → i < f → v i = u i) : WireAt a F A t v := by
  refine ⟨src.high,src.endAt.trans le,(regs 239 le_rfl (by decide)).trans src.base,
    (regs 240 (by decide) (by decide)).trans src.cols,
    (regs 241 (by decide) le_rfl).trans src.rows,?_⟩
  intro j
  have lo := src.high
  have hi := src.endAt
  have := j.isLt.trans_eq (Input.fields_length A t)
  exact (high _ (by omega) (by omega)).trans (src.words j)

theorem WireAt.entry (src : WireAt a F A t u) (ptr : u 212 = (F:ℤ)) (clean : Guest.Clean F u) :
    HotSetup.Entry a F A t u := by
  have hi := src.endAt
  unfold Input.fieldCount at hi
  refine ⟨⟨src.base,src.cols,src.rows,ptr⟩,src.high,?_,src.words,clean⟩
  rw [Nat.mul_succ,Nat.mul_assoc]
  omega

theorem WireAt.begin (src : WireAt a r.floor r.B r.t r.source)
    (e : Begin r rs d F r.growth.trial x s) : WireAt a F r.B r.t s.mem :=
  src.keep e.floor (fun _ lo hi => e.tail.old.regs _ (by unfold RoundImage.fixed; omega))
    e.tail.old.high

theorem WireAt.after_push (src : WireAt a r.floor r.B r.t r.source)
    (e : Begin r rs d F r.growth.trial x s)
    (regs : ∀ i, 239 ≤ i → i ≤ 241 → v i = s.mem i)
    (high : ∀ i, 265 ≤ i → i < F → v i = s.mem i)
    (ptr : v 212 = ((F+38 : ℕ):ℤ)) (clean : Guest.Clean (F+38) v) :
    HotSetup.Entry a (F+38) r.B r.t v :=
  ((src.begin e).keep (Nat.le_add_right ..) regs high).entry ptr clean

namespace Warm
variable (a₀ : Warm p L r rs F)
include a₀

/-- Confinement of every high address in the setup footprint. -/
theorem write (high : 257 ≤ i) (hit : i ∈ HotSetup.writes true (F+38) m n) :
    F+38 ≤ i ∧ i < prepared F m n ∧ Inside p L r rs F r.growth.trial i := by
  rw [HotSetup.mem_writes,HotSetup.mem_scratch] at hit
  have step := (HotSetup.order (F+38) m n).1
  have stop : shift (F+38) m n ≤ prepared F m n :=
    (HotSetup.order (F+38) m n).2.1.trans (HotSetup.order (F+38) m n).2.2
  have delta : shift (F+38) m n = F+38+n+2*m+2*m+2 := rfl
  change _ ∨ _ ∨ _ ∧ i < prepared F m n at hit
  exact ⟨by omega,by omega,a₀.setup.point (by omega) (by omega)⟩

/-- The post-setup frontier is read afresh in both registers. -/
theorem cursors (out : HotSetup.Output true a (F+38) b A t w u) :
    (u 212).toNat = prepared F m n ∧ (u 213).toNat = prepared F m n ∧
    bits (u 212) ≤ p.width r.c n L ∧ bits (u 213) ≤ p.width r.c n L ∧
    Inside p L r rs F r.growth.trial ((u 212).toNat + 18) := by
  have left := a₀.setup.port out.ports.free
  have right := a₀.setup.port out.next
  exact ⟨left.1,right.1,left.2,right.2,by rw [left.1]; exact a₀.push.right⟩

/-- The lift, both cleared inputs and both cache pointers are within the
actual setup allocation. The saved original wire can precede that area. -/
theorem pointers (out : HotSetup.Output true a (F+38) b A t w u)
    (port : i = 218 ∨ i = 219 ∨ i = 232 ∨ i = 233 ∨ i = 234) :
    F+38 ≤ (u i).toNat ∧ (u i).toNat ≤ prepared F m n ∧
    Inside p L r rs F r.growth.trial (u i).toNat ∧ bits (u i) ≤ p.width r.c n L := by
  have aux {j k : ℕ} (eq : u j = (k:ℤ)) (lo : F+38 ≤ k) (hi : k ≤ prepared F m n) :
      F+38 ≤ (u j).toNat ∧ (u j).toNat ≤ prepared F m n ∧
        Inside p L r rs F r.growth.trial (u j).toNat ∧ bits (u j) ≤ p.width r.c n L := by
    rw [eq,Int.toNat_natCast,Setup.bits_nat]
    exact ⟨lo,hi,a₀.setup.point lo hi,a₀.setup.address hi⟩
  have lo := (HotSetup.order (F+38) m n).1
  have top : prepared F m n = rightCache (shift (F+38) m n) m n + CacheRAM.cells n := rfl
  rcases port with rfl | rfl | rfl | rfl | rfl
  · apply aux out.ptr.lift
    · exact lo
    · exact (HotSetup.order (F+38) m n).2.1.trans (HotSetup.order (F+38) m n).2.2
  all_goals
    first | apply aux out.ptr.left | apply aux out.ptr.right |
      apply aux out.ptr.first | apply aux out.ptr.second
  all_goals
    simp only [top,rightCache,leftCache,WarmClear.limit,rightBase,leftBase,WarmClear.after_eq]
    omega

/-- Run the unchanged cached setup at any host address. The exact
execution, cost and frontier assertions refer to the same exits. -/
theorem cached (e : HotSetup.Entry a (F+38) r.B r.t s.mem)
    (rank : LinearIndependent ℚ r.B.col) (live : s.halted = false)
    (site : Guest.Placed P s.pc (HotSetup.code s.pc)) :
    let b := (cvpBits r.B r.t).length
    bits (s.mem 212) ≤ p.width r.c n L ∧
    ∃ μ, HotSetup.Execution true P s a (F+38) b r.B r.t μ ∧
      FlagImage.Stage P s (HotSetup.price true (F+38) m n b s.pc) (Draw.fairBits n)
        (HotSetup.Ready true s a (F+38) b r.B r.t) μ ∧
      ∀ y ∈ μ.support, (y.state.mem 212).toNat = prepared F m n ∧
        Inside p L r rs F r.growth.trial (y.state.mem 212).toNat ∧
        Inside p L r rs F r.growth.trial ((y.state.mem 212).toNat + 18) := by
  obtain ⟨μ,exec,stage⟩ := HotSetup.cached_stage e rank live site
  refine ⟨(a₀.outer.port e.free).2,μ,exec,stage,?_⟩
  intro y hy
  have ports := a₀.cursors (stage.post y hy).1.result
  exact ⟨ports.1,by rw [ports.1]; exact a₀.setup.right,ports.2.2.2.2⟩

end Warm

#print axioms WireAt.after_push
#print axioms Warm.write
#print axioms Warm.pointers
#print axioms Warm.cursors
#print axioms HotSetup.code
#print axioms Warm.cached

end CVPRelease.RoundArena
