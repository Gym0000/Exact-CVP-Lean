import ExactCVP.ReleaseQueryRAMPlaced

/-! # Common denominators, cleared bases and integer suffixes -/

namespace CVPRelease.QueryRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun FitsTable TableAt)
open MatVec (Mat Vec)
open Spec (Basis)
open scoped Matrix
open LinftySVP.Algorithm.Structured.Named.Op (lower)

variable {W : Window} {s u : Memory} {m n p q r w k : ℕ} {e : ℤ}
  {X : Mat m n} {D : Mat n n} {A : Basis m n}

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.Machine.Primitives (coinFree)

variable {P : Program} {x y v : State} {E : Finset ℕ} {t : Text} {j b : ℕ}

/-- No rational basis is needed at entry. -/
theorem rational_run (lay : Layout W p q r m n) (inp : Input p q r e X D s)
    (bound : Bounds w e X D) (hw : width m n w ≤ W.width) :
    Runs W queryText s (ticks m n w) (writes r m n)
      (fun u => Output r w (Rect.computeQuery (rational X e) D) u ∧ Input p q r e X D u) :=
  query_run lay inp (rational_rep X bound.pos) bound hw

theorem identity_fits (n : ℕ) (hw : 1 ≤ w) : FitsTable w (1 : Mat n n) := by
  intro i j
  rw [Matrix.one_apply]
  split
  · exact hw
  · exact Nat.zero_le _

/-- The identity is supplied as an ordinary physical right matrix. All n
multiplications and the gcd reduction are still charged for each entry. -/
theorem identity_run (lay : Layout W p q r m n) (inp : Input p q r e X 1 s)
    (rep : Represents X e A) (pos : 0 < e) (he : bits e ≤ w) (hx : FitsTable w X)
    (hw : width m n w ≤ W.width) :
    Runs W queryText s (ticks m n w) (writes r m n)
      (fun u => Output r w A u ∧ Input p q r e X 1 u) := by
  have one : 1 ≤ w := le_trans (show 1 ≤ bits e from
    Nat.size_le_size (show 1 ≤ e.natAbs by omega)) he
  have h := query_run lay inp rep ⟨pos,he,hx,identity_fits n one⟩ hw
  rwa [identity_eq] at h

theorem projection_run {t : Fin m → ℚ} (hA : LinearIndependent ℚ A.col) (hk : k ≤ n)
    (lay : Layout W p q r m (n-k))
    (inp : Input p q r (GramScale.common A t k) (suffix A t k) 1 s)
    (he : bits (GramScale.common A t k) ≤ w) (hx : FitsTable w (suffix A t k))
    (hw : width m (n-k) w ≤ W.width) :
    Runs W queryText s (ticks m (n-k) w) (writes r m (n-k))
      (fun u => WordsAt u r (Spec.basisFields (Projector.image A k))) := by
  obtain ⟨pos,rep⟩ := suffix_rep t hA hk
  exact (identity_run lay inp rep pos he hx hw).result (fun _ _ h => h.1.fields)

def cleared (A : Basis m n) (t : Fin m → ℚ) : Mat m n :=
  Matrix.of (Twice.prepare A t t 0).matrix

theorem twice_run (t : Fin m → ℚ) (lay : Layout W p q r m n)
    (args : Args p q r m n (Twice.inputDen A t) s)
    (left : TableAt s p (Twice.prepare A t t 0).matrix) (right : TableAt s q D)
    (he : bits (Twice.inputDen A t : ℤ) ≤ w) (hx : FitsTable w (Twice.prepare A t t 0).matrix)
    (hd : FitsTable w D) (hw : width m n w ≤ W.width) :
    Runs W queryText s (ticks m n w) (writes r m n)
      (fun u => Output r w (Rect.computeQuery A D) u ∧
        Input p q r (Twice.inputDen A t) (cleared A t) D u) := by
  have pos : 0 < (Twice.inputDen A t : ℤ) := by
    rw [Twice.inputDen_eq]
    exact_mod_cast CVPBase.Distance.denominator_pos A t
  exact query_run lay ⟨args,left,right⟩ (twice_rep A t) ⟨pos,he,hx,hd⟩ hw

/-- Use physical input words as the mathematical parameters. No logical
specification of any unrelated cell is needed. -/
theorem from_memory (lay : Layout W p q r m n) (args : Args p q r m n e x.mem)
    (left : Edge.RegionFits x.mem p (m*n) w) (right : Edge.RegionFits x.mem q (n*n) w)
    (pos : 0 < e) (he : bits e ≤ w) (hw : width m n w ≤ W.width)
    (live : x.halted = false) (here : At P x.pc (code x.pc)) :
    let M := Matrix.of (Edge.tableView x.mem p m n)
    let N := Matrix.of (Edge.tableView x.mem q n n)
    ∃ y k, Returned W P x y queryText k (ticks m n w) (writes r m n) ∧
      Output r w (Rect.computeQuery (rational M e) N) y.mem ∧ Input p q r e M N y.mem :=
  query_placed lay ⟨args,fun _ _ => rfl,fun _ _ => rfl⟩ (rational_rep _ pos)
    ⟨pos,he,left.rows,right.rows⟩ hw live here

#print axioms identity_run
#print axioms projection_run
#print axioms twice_run
#print axioms from_memory

end CVPRelease.QueryRAM
