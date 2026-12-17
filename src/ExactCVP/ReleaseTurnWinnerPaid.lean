import ExactCVP.ReleaseTurnWinnerRun

/-! # Pricing the outer call at an arbitrary live site -/
namespace CVPRelease.TurnWinner

open LinftySVP.Algorithm (Memory Program State bits run)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open ScoreRAM (tickPrice wordBound)
open ScoreFold (Reply Row value)
open FlagImage (Local Stage)

variable {m n w d F L p q k : ℕ} {B : Basis m n} {t : Fin m → ℚ}
  {old : Reply n} {z : Row n} {P : Program} {s b : State} {a : Option (Coeff n)}

/-- The extra instruction for the first installation is included on every visit. -/
def fee (F L w d m n : ℕ) :=
  tickPrice F L (max w d) m n * (m*(10*n+17)+30)

theorem fee_mono {G K w' d' : ℕ} (mem : F ≤ G) (pc : L ≤ K)
    (width : w ≤ w') (scratch : d ≤ d') :
    fee F L w d m n ≤ fee G K w' d' m n := by
  have addr := Nat.size_le_size (max_le_max mem pc)
  have words : wordBound F L (max w d) m n ≤ wordBound G K (max w' d') m n := by
    unfold wordBound
    omega
  unfold fee tickPrice
  gcongr

/-- A quartic polynomial in the two dimensions and binary lengths. -/
theorem fee_polynomial (F L w d m n : ℕ) :
    fee F L w d m n ≤ 600 * (m + n + w + d + (max F L).size + 2)^4 := by
  let S := m + n + w + d + (max F L).size + 2
  have two : 2 ≤ S := by unfold S; omega
  have addr : (max F L).size ≤ S := by unfold S; omega
  have width : wordBound F L (max w d) m n + 1 ≤ 4*S := by
    have : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
    have : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
    unfold wordBound S
    omega
  have unit : tickPrice F L (max w d) m n ≤ 20*S^2 := by
    calc
      _ ≤ 1 + 3*S + (4*S)^2 := by unfold tickPrice; gcongr
      _ ≤ _ := by nlinarith
  have count : m*(10*n+17)+30 ≤ 30*S^2 := by
    have hm : m ≤ S := by unfold S; omega
    have hn : n ≤ S := by unfold S; omega
    calc
      _ ≤ S*(10*S+17)+30 := by gcongr
      _ ≤ _ := by nlinarith
  exact (Nat.mul_le_mul unit count).trans_eq (show 20*S^2 * (30*S^2) = 600*S^4 by ring)

/-- The original encoding also suffices to pay for the two cleared arrays. -/
theorem wire_polynomial (B : Basis m n) (t : Fin m → ℚ) (k F L d : ℕ) :
    fee F L (ScoreRAM.wireWidth B t k) d m n ≤
      600 * (m + n + 2*(Spec.cvpBits B t).length + k + d + (max F L).size + 2)^4 := by
  apply (fee_polynomial ..).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  unfold ScoreRAM.wireWidth
  omega

/-- Convert the exact physical certificate to the deterministic stage interface. -/
theorem asLocal {len bound : ℕ} {E : Finset ℕ} {log : Edge.Log}
    (paid : ScoreFold.Paid F L w m n P s b len k E log) (count : k ≤ bound) :
    Local P s b (tickPrice F L w m n * bound) := by
  have pos : 0 < tickPrice F L w m n := by unfold tickPrice; omega
  have bill := Nat.mul_le_mul_left (tickPrice F L w m n) count
  exact ⟨⟨k,(Nat.le_mul_of_pos_left k pos).trans bill,paid.run_eq⟩,
    paid.time.trans (Nat.add_le_add_left bill _),paid.live⟩

/-- Includes exact PMF and clock bounds, live fallthrough, prefix operand
and write bounds, and the physical indirect observation at every tick. -/
abbrev Paid (F L w d m n : ℕ) (P : Program) (s b : State) (k : ℕ) (log : Edge.Log) :=
  ScoreFold.Paid F L (max w d) m n P s b 63 k writes log

theorem placed (h : Args F w p q B t z s.mem) (inc : Incumbent F w B t old s.mem)
    (save : bits (s.mem 220) ≤ d) (live : s.halted = false)
    (here : At P s.pc (code s.pc)) (limit : s.pc+63 ≤ L) :
    ∃ b, Paid F L w d m n P s b (ticks m old z) (accesses p q B t old z) ∧
      Local P s b (fee F L w d m n) ∧ Post F w p q B t old z s.mem b.mem := by
  obtain ⟨_,tr,out⟩ := path h inc save
  obtain ⟨b,paid,post⟩ := ScoreFold.pay (post := Post F w p q B t old z s.mem)
    tr (no_stores ..) out live here limit
  exact ⟨b,paid,asLocal paid (ticks_le ..),post⟩

/-- Specialize both extra bounds at entry. In particular any signed caller
value in 220 is permitted, without a scratch initialization premise. -/
theorem placed_here (h : Args F w p q B t z s.mem) (inc : Incumbent F w B t old s.mem)
    (live : s.halted = false) (here : At P s.pc (code s.pc)) :
    let d := bits (s.mem 220)
    ∃ b, Paid F (s.pc+63) w d m n P s b (ticks m old z) (accesses p q B t old z) ∧
      Local P s b (fee F (s.pc+63) w d m n) ∧ Post F w p q B t old z s.mem b.mem :=
  placed h inc le_rfl live here le_rfl

/-- A caller can carry just the optional online answer. -/
theorem step (h : Args F w p q B t z s.mem) (prev : Invariant F w B t a s.mem)
    (save : bits (s.mem 220) ≤ d) (live : s.halted = false)
    (here : At P s.pc (code s.pc)) (limit : s.pc+63 ≤ L) :
    ∃ b, Local P s b (fee F L w d m n) ∧ b.pc = s.pc+63 ∧
      Post F w p q B t (read n s.mem) z s.mem b.mem ∧
      Invariant F w B t (OnlineLimit.improve B t a (some z.2)) b.mem := by
  obtain ⟨o,inc,rfl⟩ := prev
  obtain ⟨b,paid,exec,out⟩ := placed h inc save live here limit
  rw [inc.read_eq]
  exact ⟨b,exec,paid.next,out,out.invariant⟩

theorem stage (h : Args F w p q B t z s.mem) (prev : Invariant F w B t a s.mem)
    (save : bits (s.mem 220) ≤ d) (live : s.halted = false)
    (here : At P s.pc (code s.pc)) (limit : s.pc+63 ≤ L) :
    ∃ μ, Stage P s (fee F L w d m n) (PMF.pure (OnlineLimit.improve B t a (some z.2)))
      (fun ans b => b.pc = s.pc+63 ∧ b.halted = false ∧
        Post F w p q B t (read n s.mem) z s.mem b.mem ∧ Invariant F w B t ans b.mem) μ := by
  obtain ⟨b,mv,next,out,inv⟩ := step h prev save live here limit
  exact Stage.point mv _ ⟨next,mv.live,out,inv⟩

/-- The only indirect operands are read-only fields of the original
matrix, target and incoming row, all strictly below the frontier. -/
theorem accesses_allowed {u : Memory} (h : Args F w p q B t z u) (old : Reply n) :
    ∀ e ∈ accesses p q B t old z, GroupWinner.Allowed F w m n p q z.1 u e := by
  have no : GroupWinner.Allowed F w m n p q z.1 u none := trivial
  rw [accesses,List.forall_mem_append,List.forall_mem_append]
  refine ⟨⟨by simp [no],?_⟩,by simp [no]⟩
  rw [ScoreFold.updateLog,List.forall_mem_append,List.forall_mem_append,
    ScoreRAM.scoreLog,List.forall_mem_append]
  refine ⟨by simp [no],⟨by simp [no],ScoreRAM.coreLog_all no ?_ ?_ ?_⟩,?_⟩
  · intro i j
    have mem := Edge.row_mem p i j
    have := mem_rg.mp mem
    have := h.data.xHigh
    have := h.data.xEnd
    exact ⟨by omega,by omega,h.data.xs i j,h.data.hx i j,.inl mem⟩
  · intro i
    have := h.data.vHigh
    have := h.data.vEnd
    exact ⟨by omega,by omega,h.data.vs i,h.data.hv i,.inr (.inl (mem_rg.mpr (by omega)))⟩
  · intro i
    have := h.row.high
    have := h.row.finish
    exact ⟨by omega,by omega,h.row.data i,h.row.fit i,.inr (.inr (mem_rg.mpr (by omega)))⟩
  · cases old <;> simp [ScoreFold.commitLog,no]

theorem indirect_safe (paid : Paid F L w d m n P s b k (accesses p q B t old z))
    (h : Args F w p q B t z s.mem) :
    ∀ i < k, ∀ u ∈ (run P i s).support,
      GroupWinner.Allowed F w m n p q z.1 s.mem (Chunks.indirect u.mem P[u.pc]?) := by
  intro i lt u hu
  have idx : i < (accesses p q B t old z).length := lt.trans_eq paid.length.symm
  rw [paid.follows i idx u hu]
  exact accesses_allowed h old _ (List.getElem_mem idx)

#print axioms fee_mono
#print axioms fee_polynomial
#print axioms wire_polynomial
#print axioms asLocal
#print axioms placed
#print axioms placed_here
#print axioms step
#print axioms stage
#print axioms indirect_safe

end CVPRelease.TurnWinner
