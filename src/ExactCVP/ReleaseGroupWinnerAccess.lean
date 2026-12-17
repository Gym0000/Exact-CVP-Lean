import ExactCVP.ReleaseGroupWinnerPlaced

/-! # Indirect reads and preservation at intermediate instructions -/

namespace CVPRelease.GroupWinner

open CVP.Parameters (Schedule)
open LinftySVP.Algorithm (Memory Program State run bits)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open ScoreFold (Reply Row)
open Spec (Basis)

variable {m n w F L p q j i v g k : ℕ} {c : Schedule} {B : Basis m n} {t : Fin m → ℚ}
  {old : Reply n} {z : Row n} {P : Program} {s b : State} {a : Memory}

/-- The only three possible sources of an indirect read. Even if the
old row lives elsewhere, its coordinates need never be loaded. -/
def Allowed (F w m n p q r : ℕ) (s : Memory) : Option Chunks.Access → Prop
  | none => True
  | some (.write _ _) => False
  | some (.read d y) =>
    265 ≤ d ∧ d < F ∧ s d = y ∧ bits y ≤ w ∧
      (d ∈ rg p (m*n) ∨ d ∈ rg q m ∨ d ∈ rg r n)

theorem accesses_allowed (h : Args c F w p q v j i B t z a) (old : Reply n) :
    ∀ e ∈ accesses p q B t old z, Allowed F w m n p q z.1 a e := by
  have no : Allowed F w m n p q z.1 a none := trivial
  rw [accesses, List.forall_mem_append, List.forall_mem_append]
  refine ⟨⟨by simp [no], ?_⟩, ?_⟩
  · rw [ScoreFold.updateLog, List.forall_mem_append, List.forall_mem_append,
      ScoreRAM.scoreLog, List.forall_mem_append]
    refine ⟨by simp [no], ⟨by simp [no], ScoreRAM.coreLog_all no ?_ ?_ ?_⟩, ?_⟩
    · intro a b
      have mem := Edge.row_mem p a b
      have := mem_rg.mp mem
      have := h.data.xHigh
      have := h.data.xEnd
      exact ⟨by omega, by omega, h.data.xs a b, h.data.hx a b, .inl mem⟩
    · intro a
      have := h.data.vHigh
      have := h.data.vEnd
      exact ⟨by omega, by omega, h.data.vs a, h.data.hv a, .inr (.inl (mem_rg.mpr (by omega)))⟩
    · intro a
      have := h.row.high
      have := h.row.finish
      exact ⟨by omega, by omega, h.row.data a, h.row.fit a, .inr (.inr (mem_rg.mpr (by omega)))⟩
    · cases old <;> simp [ScoreFold.commitLog, no]
  · rw [List.forall_mem_append]
    simp [no]

theorem Paid.indirect_safe (exec : Paid c F L w m n v g P s b k (accesses p q B t old z))
    (h : Args c F w p q v j i B t z s.mem) :
    ∀ l < k, ∀ u ∈ (run P l s).support,
      Allowed F w m n p q z.1 s.mem (Chunks.indirect u.mem P[u.pc]?) := by
  intro l lt u hu
  have idx : l < (accesses p q B t old z).length := lt.trans_eq exec.length.symm
  rw [exec.follows l idx u hu]
  exact accesses_allowed h old _ (List.getElem_mem idx)

/-- The balance, protected bank words and entire high memory are constant
even during the scoring loops. -/
theorem Paid.unchanged_at {log : Edge.Log} (exec : Paid c F L w m n v g P s b k log)
    {l : ℕ} {u : State} (le : l ≤ k) (hu : u ∈ (run P l s).support) :
    u.mem 135 = s.mem 135 ∧
    (∀ a, 135 ≤ a → a < 200 → a ≠ 172 → a ≠ 173 → (a < 183 ∨ 186 < a) →
      u.mem a = s.mem a) ∧
    (∀ a, 257 ≤ a → u.mem a = s.mem a) := by
  have fr := exec.frame_at le hu
  exact ⟨fr 135 (by decide),bank fr,high fr⟩

#print axioms accesses_allowed
#print axioms Paid.indirect_safe
#print axioms Paid.unchanged_at

end CVPRelease.GroupWinner
