import ExactCVP.ReleaseSafeStartPC

/-!
# Determinism and independence of the continuation bodies

Only the size of the fallthrough code occurs in the first 178 instructions.
Each supported prefix is a point mass. It is identical even in a host that
replaces both arms with unrelated instructions after those first 178.
-/

namespace CVPRelease.SafeStart

open LinftySVP.Algorithm (Program State Memory Instr bits addressBits run loadBits init execute
  WellFormed space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib (WordsAt PrefixIn rg)
open RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule)
open Spec (Basis cvpBits)

variable {m n k j i e : ℕ} {P Q R : Program} {s z v : State} {B : Basis m n}
  {t : Fin m → ℚ} {c : Schedule} {yes no : Text}

/-- Exact initial image through the jump at 177, with both arms removed. -/
def front (c : Schedule) (noSize : ℕ) : Program :=
  Input.loader ++ (moveCode 88 ++ (fragment ctl (lowered (publishText c)) 99 ++
    (fragment ctl (lowered Branch.branchText) 109 ++ [.jmpPos 30 (180+noSize)])))

theorem front_length (c : Schedule) (noSize : ℕ) : (front c noSize).length = 178 := by
  simp only [front, List.length_append, Input.loader_length, move_length,
    LinftySVP.Algorithm.Structured.fragment_length, publish_size, Branch.code_size]
  rfl

theorem front_clean (c : Schedule) (noSize : ℕ) : (front c noSize).all Pilot.Relay.oldClean = true := by
  rw [front, List.all_append, show Input.loader.all Pilot.Relay.oldClean = true from Input.code_clean 0,
    List.all_append, List.all_append, List.all_append]
  rfl

private theorem at_join (a₁ : At P e Q) (a₂ : At P (e+Q.length) R) : At P e (Q ++ R) := by
  intro r hr
  rw [List.length_append] at hr
  by_cases before : r < Q.length
  · rw [List.getElem?_append_left before, a₁ _ before]
  · rw [List.getElem?_append_right (by omega)]
    rw [← a₂ (r-Q.length) (by omega), show e + Q.length + (r-Q.length) = e+r by omega]

theorem front_at (h : At P 0 (program c yes no)) : At P 0 (front c (lowered no).size) := by
  have after := h.right
  rw [Input.loader_length, Nat.zero_add] at after
  have gateHere := after.right
  rw [move_length] at gateHere
  have last : At P 177 (fragment ctl (.ifPos 30 (lowered yes) (lowered no)) 177) :=
    gateHere.second.second
  have head := (LinftySVP.Algorithm.Structured.Returning.if_parts last).1
  rw [show 177+(lowered no).size+3 = 180+(lowered no).size by omega] at head
  have guard : At P 177 [.jmpPos 30 (180+(lowered no).size)] := by
    intro r hr
    obtain rfl : r = 0 := Nat.lt_one_iff.mp hr
    exact head
  unfold front
  apply at_join h.left
  rw [Input.loader_length, Nat.zero_add]
  apply at_join after.left
  rw [move_length]
  apply at_join gateHere.first
  rw [LinftySVP.Algorithm.Structured.fragment_length, publish_size]
  apply at_join gateHere.second.first
  rw [LinftySVP.Algorithm.Structured.fragment_length, Branch.code_size]
  exact guard

private theorem deterministic (clean : P.all Pilot.Relay.oldClean = true) (i : ℕ) (s : State) :
    ∃ v, run P i s = PMF.pure v := by
  induction i generalizing s with
  | zero => exact ⟨s, rfl⟩
  | succ i ih =>
    have one : ∃ u, LinftySVP.Algorithm.step P s = PMF.pure u := by
      unfold LinftySVP.Algorithm.step FasterSVP.RAM.step
      split
      · exact ⟨_, rfl⟩
      · cases fetch : P[s.pc]? with
        | none => exact ⟨_, rfl⟩
        | some op =>
          have ok := List.all_eq_true.mp clean op (List.mem_of_getElem? fetch)
          cases op <;> first | exact ⟨_, rfl⟩ | contradiction
    obtain ⟨u, hu⟩ := one
    change ∃ v, (LinftySVP.Algorithm.step P s).bind (run P i) = PMF.pure v
    rw [hu, PMF.pure_bind]
    exact ih u

namespace Public

variable (h : Public P z c B t yes no k)
include h

theorem front_run :
    run (front c (lowered no).size) k (init (loadBits (cvpBits B t))) = PMF.pure z := by
  have here := front_at (P := P) (c := c) (yes := yes) (no := no) h.place
  have eq : P.take 178 = front c (lowered no).size := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < 178
    · rw [List.getElem?_take_of_lt hi]
      simpa only [Nat.zero_add] using here i (by rw [front_length]; exact hi)
    · rw [List.getElem?_eq_none (by rw [List.length_take]; omega),
        List.getElem?_eq_none (by rw [front_length]; omega)]
  rw [← eq]
  exact h.cut_run

theorem pure_prefix (hi : i ≤ k) :
    ∃ v, execute P (cvpBits B t) i = PMF.pure v ∧ (i < k → v.pc < 178) := by
  have here := front_at (P := P) (c := c) (yes := yes) (no := no) h.place
  obtain ⟨v, hv⟩ := deterministic (front_clean c (lowered no).size) i (init (loadBits (cvpBits B t)))
  have law := (Input.run_extension h.front_run h.live here hi).trans hv
  exact ⟨v, law, fun earlier => h.before_arm earlier (by rw [law]; simp)⟩

theorem unique {otherYes otherNo : Text} (g : Public P v c B t otherYes otherNo j) :
    k = j ∧ z = v := by
  have hk : 178 ≤ z.pc := by
    have pc : z.pc = armPC 0 no (Regime.main c n) := h.pc
    unfold armPC at pc
    split at pc <;> omega
  have hj : 178 ≤ v.pc := by
    have pc : v.pc = armPC 0 otherNo (Regime.main c n) := g.pc
    unfold armPC at pc
    split at pc <;> omega
  have same : k = j := by
    rcases lt_trichotomy k j with lt | eq | gt
    · exact (Nat.not_lt_of_ge hk (g.before_arm lt (by rw [h.law]; simp))).elim
    · exact eq
    · exact (Nat.not_lt_of_ge hj (h.before_arm gt (by rw [g.law]; simp))).elim
  subst j
  have mem : z ∈ (run P k (init (loadBits (cvpBits B t)))).support := by rw [h.law]; simp
  rw [g.law, PMF.mem_support_pure_iff] at mem
  exact ⟨rfl, mem⟩

end Public

/-- The entry time and full state, including both counters, may be chosen
before either continuation body and before the enclosing suffix. -/
theorem uniform (B : Basis m n) (t : Fin m → ℚ) (schedule : 0 < n → 100000 ≤ c.q)
    (no : Text) :
    ∃ k z, Ready c B t z.mem ∧ z.halted = false ∧ z.pc = armPC 0 no (Regime.main c n) ∧
      ∀ P : Program, At P 0 (front c (lowered no).size) →
        execute P (cvpBits B t) k = PMF.pure z ∧
        (∀ i ≤ k, ∃ u, execute P (cvpBits B t) i = PMF.pure u ∧ (i < k → u.pc < 178)) ∧
        ∀ fuel, execute P (cvpBits B t) (k+fuel) = run P fuel z := by
  obtain ⟨k, z, h⟩ := start B t schedule
    (LinftySVP.Algorithm.Structured.At.self (program c .skip no))
  have orig := front_at (LinftySVP.Algorithm.Structured.At.self (program c .skip no))
  refine ⟨k, z, h.ready, h.live, h.pc, fun H here => ?_⟩
  have law := (Input.run_extension h.front_run h.live here le_rfl).trans h.front_run
  refine ⟨law, ?_, Input.continue_run law⟩
  intro i hi
  obtain ⟨u, hu, pc⟩ := h.pure_prefix hi
  exact ⟨u, (Input.run_extension h.front_run h.live here hi).trans
    ((Input.run_extension h.front_run h.live orig hi).symm.trans hu), pc⟩

end CVPRelease.SafeStart

#print axioms CVPRelease.SafeStart.front
#print axioms CVPRelease.SafeStart.Public.front_run
#print axioms CVPRelease.SafeStart.Public.pure_prefix
#print axioms CVPRelease.SafeStart.Public.unique
#print axioms CVPRelease.SafeStart.uniform
