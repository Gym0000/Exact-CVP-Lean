import ExactCVP.ReleaseScoreRAMTable

/-! # The actual sequence of stores, including repeated coefficient rows -/

namespace CVPRelease.ScoreRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog loopLog_length)

open Chunks (Access Follows)

variable {W : Window} {s y : Memory} {p q r out m n u w : ℕ}
  {X : IntTable m n} {v : Fin m → ℤ} {Z : IntTable u n}

def storeOf : Option Access → Option (ℕ × ℤ)
  | some (.write a z) => some (a,z)
  | _ => none

def stores (l : Log) := l.filterMap storeOf

theorem stores_append (l d : Log) : stores (l++d) = stores l ++ stores d :=
  List.filterMap_append

theorem no_loop_stores {d : ℕ} {f : Fin d → Log} (h : ∀ i, stores (f i) = [])
    (k : ℕ) (hk : k ≤ d) : stores (loopLog f k hk) = [] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [loopLog, stores_append, stores_append, stores_append, h, ih]
    rfl

theorem core_no_stores (p q r : ℕ) (X : IntTable m n) (v : Fin m → ℤ) (z : Fin n → ℤ) :
    stores (coreLog p q r X v z) = [] := by
  rw [coreLog, stores_append, no_loop_stores]
  · rfl
  intro i
  rw [rowLog, stores_append, stores_append, dotLog, stores_append, no_loop_stores]
  · rfl
  · intro j
    rfl

theorem cell_store (p q r out : ℕ) (X : IntTable m n) (v : Fin m → ℤ) (Z : IntTable u n)
    (i : Fin u) : stores (cellLog p q r out X v Z i) = [(out+i.val, scores X v Z i)] := by
  rw [cellLog, stores_append, core_no_stores]
  rfl

theorem loop_stores {d : ℕ} {f : Fin d → Log} (a : Fin d → ℕ × ℤ)
    (h : ∀ i, stores (f i) = [a i]) (k : ℕ) (hk : k ≤ d) :
    stores (loopLog f k hk) = List.ofFn (fun i : Fin k => a (i.rev.castLE hk)) := by
  induction k with
  | zero => simp [loopLog, stores, storeOf]
  | succ k ih =>
    rw [loopLog, stores_append, stores_append, stores_append, h, ih, List.ofFn_succ]
    change a ⟨k,hk⟩ :: List.ofFn _ = _ :: _
    congr 1
    · apply congrArg List.ofFn
      funext i
      apply congrArg a
      apply Fin.ext
      simp [Fin.rev]

theorem table_order (p q r out : ℕ) (X : IntTable m n) (v : Fin m → ℤ) (Z : IntTable u n) :
    stores (tableLog p q r out X v Z) = List.ofFn (fun i : Fin u => (out+i.val, scores X v Z i)) := by
  rw [tableLog, stores_append, loop_stores
    (fun k : Fin u => (out+k.rev.val, scores X v Z k.rev)) (fun k => cell_store p q r out X v Z k.rev)]
  change List.ofFn _ = _
  apply congrArg List.ofFn
  funext i
  have eq : (i.rev.castLE (le_refl u)).rev = i := Fin.rev_rev i
  rw [eq]

/-- Every supported state of the actual caller exhibits the indicated
opcode observation. Filtering the log yields precisely u ordered writes. -/
theorem table_trace (lay : TableLayout W p q r out m n u) (h : TableInput p q r out X v Z s)
    (hx : FitsTable w X) (hv : Fits w v) (hz : FitsTable w Z)
    (wide : scoreWidth w m n ≤ (W.env 0).width)
    (P : Program) (a : State) (mem : a.mem = s) (live : a.halted = false)
    (code : At P a.pc (tableProgram a.pc)) :
    ∃ l : Log, l.length = tableTicks u m n ∧ Follows P a l ∧
      stores l = List.ofFn (fun i : Fin u => (out+i.val, score X v (Z i))) := by
  obtain ⟨_, tr, _⟩ := table_exact lay h hx hv hz wide
  exact ⟨_, tr.length, tr.accesses P a mem live code, table_order ..⟩

theorem score_accesses {z : Fin n → ℤ} (lay : Layout W p q r m n) (h : ScoreInput p q r X v z s)
    (hx : FitsTable w X) (hv : Fits w v) (hz : Fits w z)
    (wide : scoreWidth w m n ≤ (W.env 0).width) :
    Observed scoreText s (scoreLog p q r X v z) ∧ stores (scoreLog p q r X v z) = [] := by
  obtain ⟨_, tr, _⟩ := score_exact lay h hx hv hz wide
  refine ⟨tr.accesses, ?_⟩
  rw [scoreLog, stores_append, core_no_stores]
  rfl

#print axioms table_order
#print axioms table_trace
#print axioms score_accesses

end CVPRelease.ScoreRAM
