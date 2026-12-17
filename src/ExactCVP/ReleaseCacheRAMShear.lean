import ExactCVP.ReleaseCacheRAMLink

/-! # Executing the existing downstream batch without a memory reset -/

namespace CVPRelease.CacheRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column Table dot basis)
open GramRAM (Packed Small DotInput DotLayout GramLayout dotText dotTicks dotWrites
  dotWidth dot_bits dot_fits dot_exact mem_dotWrites Placed code)
open Edge (ExactRun RowAt Fits)

variable {W : Window} {s u : Memory} {p q a m n w k : ℕ} {D : ℤ}
  {X : Data m n} {y : Column m} {S : Table m n}

variable {b dst t : ℕ} {T : ZM n n} {P : Program} {z : State}

/-- A bound computed from the original columns and the separate matrix,
without hypotheses on the generated cache. -/
def shearBits (m n w t : ℕ) := max (GramInteger.storeBits m n w) t

theorem row_fits (ind : LinearIndependent ℚ (basis X).col) (small : Small w X y)
    (mat : ∀ i j, bits (T i j) ≤ t) (i : Fin n) (pos : 0 < T i i) :
    ShearRAM.Fits
      (ShearRAM.fromCache (LevelReuse.extract D X y (GramCore.run X y n)) T i)
      (shearBits m n w t) := by
  have all := GramInteger.run_bounded (B := w) ind small.1 small.2 n
  have dg := ((GramInteger.run_correct ind y le_rfl).frozen i i.isLt).diagonal_pos ind
  exact ⟨fun j => (all.pairing i _ (small.1 j)).trans (le_max_left ..),
    (all.pairing i _ small.2).trans (le_max_left ..),
    fun l j => (mat l j).trans (le_max_right ..),mul_pos dg pos⟩

def batchText : Text := .seq linkedText ShearRAM.batchText
def batchProgram := code batchText
def batchTicks (m n w t k : ℕ) :=
  linkedTicks m n + ShearRAM.batchTicks n (shearBits m n w t) k
def batchWrites (p a dst m n k : ℕ) :=
  linkedWrites p a m n ∪ ShearRAM.batchWrites dst n k

theorem batch_size : (lowered batchText).size = 302 := rfl
theorem batch_length (pc : ℕ) : (batchProgram pc).length = 302 := GramRAM.code_length ..
theorem batch_clean : coinFree (lowered batchText) = true := rfl

/-- As a consumer check, actually invoke the 131-instruction shear image.
Only the diagonal entries selected by the requested prefix have to be positive. -/
theorem batch_runs (lay : Layout W p q a m n)
    (sep : Disjoint (rg q ((n+1)*m)) (rg p ((n+1)*m)))
    (h : Initial p q a D X y s) (ind : LinearIndependent ℚ (basis X).col)
    (small : Small w X y) (pos : 0 < D) (den : bits D ≤ (W.env 0).width)
    (wide : 3*GramActual.field m n w ≤ W.width)
    (extra : Resident W b dst k T s) (out : Disjoint (rg a (cells n)) (rg b (n*n)))
    (work : Disjoint (rg p ((n+1)*m)) (rg b (n*n))) (hk : k ≤ n)
    (consumer : ShearRAM.BatchLayout W (shearPointers a n b dst) n k)
    (mat : ∀ i j, bits (T i j) ≤ t) (diag : ∀ i : Fin n, i.val < k → 0 < T i i)
    (enough : ShearRAM.width n (shearBits m n w t) ≤ W.width) :
    Runs W batchText s (batchTicks m n w t k) (batchWrites p a dst m n k) (fun u =>
      WordsAt u dst (ShearRAM.tableWords
        (LevelReuse.extract D X y (GramCore.run X y n)) T hk)) := by
  apply (linked_runs lay sep h ind small pos den wide extra out work hk).seq
  intro u _ ready
  have fits : ∀ i, ShearRAM.Fits (ShearRAM.atRow
      (LevelReuse.extract D X y (GramCore.run X y n)) T hk i) (shearBits m n w t) :=
    fun i => row_fits (D := D) ind small mat (i.castLE hk) (diag (i.castLE hk) i.isLt)
  have result := ShearRAM.batch_runs consumer enough fits ready.batch
  simp only [shearPointers] at result
  exact result

/-- The consumer uses a variable number of normalization steps. Placement charges
the actual count, bounded by the polynomial batch budget. -/
theorem batch_placed (lay : Layout W p q a m n)
    (sep : Disjoint (rg q ((n+1)*m)) (rg p ((n+1)*m)))
    (h : Initial p q a D X y z.mem) (ind : LinearIndependent ℚ (basis X).col)
    (small : Small w X y) (pos : 0 < D) (den : bits D ≤ (W.env 0).width)
    (wide : 3*GramActual.field m n w ≤ W.width)
    (extra : Resident W b dst k T z.mem) (out : Disjoint (rg a (cells n)) (rg b (n*n)))
    (work : Disjoint (rg p ((n+1)*m)) (rg b (n*n))) (hk : k ≤ n)
    (consumer : ShearRAM.BatchLayout W (shearPointers a n b dst) n k)
    (mat : ∀ i j, bits (T i j) ≤ t) (diag : ∀ i : Fin n, i.val < k → 0 < T i i)
    (enough : ShearRAM.width n (shearBits m n w t) ≤ W.width)
    (live : z.halted = false) (here : At P z.pc (batchProgram z.pc)) :
    ∃ v steps, steps ≤ batchTicks m n w t k ∧
      Charged W P z v batchText 302 steps (batchWrites p a dst m n k) (fun u =>
        WordsAt u dst (ShearRAM.tableWords
          (LevelReuse.extract D X y (GramCore.run X y n)) T hk)) := by
  obtain ⟨u,steps,path,bound,result,fr,pre⟩ :=
    batch_runs lay sep h ind small pos den wide extra out work hk consumer mat diag enough
  have exactPath : ExactRun W batchText z.mem u steps (batchWrites p a dst m n k) :=
    ⟨path,fr,pre⟩
  obtain ⟨v,done⟩ := charge (post := fun r => WordsAt r dst (ShearRAM.tableWords
    (LevelReuse.extract D X y (GramCore.run X y n)) T hk)) exactPath result batch_size live here
  exact ⟨v,steps,bound,done⟩

#print axioms shearBits
#print axioms batchText
#print axioms batchProgram
#print axioms batchTicks
#print axioms row_fits
#print axioms batch_runs
#print axioms batch_placed
end CVPRelease.CacheRAM
