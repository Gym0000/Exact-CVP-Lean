import ExactCVP.ReleaseRootReturnTrace

/-! # The original instance and its persistent descriptor -/
namespace CVPRelease.RootReturn

open LinftySVP.Algorithm (Memory Program State bits addressBits run run_add)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagImage (Local Stage)
open Spec (Basis Coeff)
open ScoreRAM (clearedX clearedV)
open CVPBase.Distance (denominator)

/-- Parameters of the specification. There is no forest size, list cap
or correction cap in this record. The move prefix has length us.length. -/
structure Data (m n : ℕ) where
  A : Basis m n
  t : Fin m → ℚ
  us : List (Coeff n)
  fields : ℕ
  matrix : ℕ
  target : ℕ
  moves : ℕ
  d : ℕ
  a : ℕ
  x : ℕ
  y : ℕ
  b : ℤ
  q : ℤ

variable {m n H B F : ℕ} {D : Data m n} {raw : List (Coeff n)}
    {P : Program} {s z u : State} {v a : Memory}

namespace Data
variable (D : Data m n)

/-- Scale is canonical even when the two raw width words are unreduced. -/
def words : List ℤ :=
  [m,n,D.fields,D.matrix,D.target,D.moves,D.us.length,D.d,D.a,D.x,D.y,
    denominator D.A D.t,D.b,D.q]

def width := (D.words.map bits).sum
def loadWidth (B R F : ℕ) := D.width + B.size + R.size + F.size

theorem word_fit {x : ℤ} (h : x ∈ D.words) : bits x ≤ D.width :=
  List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨x,h,rfl⟩)

/-- The incoming cap field is inert. Register 126 is still arbitrary,
and ListFuel.actual supplies the cap computed by CorrFuel. -/
def plan (B F : ℕ) : CorrSpace.Plan := ⟨D.matrix,D.target,D.moves,0,B,F⟩

abbrev Start (B F : ℕ) (raw : List (Coeff n)) (s : State) :=
  ListFuel.Start (D.plan B F) D.A D.t D.us raw D.fields D.a D.d D.x D.y D.b D.q s

end Data

/-- High frame including the gap word. -/
def Kept (H : ℕ) (v a : Memory) := ∀ j, 257 ≤ j → j < H → a j = v j

theorem Kept.seq (h : Kept H v a) {c : Memory} (g : Kept B a c) (le : H ≤ B) :
    Kept H v c := fun i lo hi => (g i lo (hi.trans_le le)).trans (h i lo hi)

theorem Kept.gap (h : Kept H v a) (high : 258 ≤ H) : a 257 = v 257 := h 257 le_rfl high

theorem Kept.before (h : Kept H v a) : FlagBank.Before H v a :=
  fun i lo => h i (by omega)

structure Inputs (D : Data m n) (H : ℕ) (v : Memory) : Prop where
  fieldsHigh : 258 ≤ D.fields
  matrixHigh : 258 ≤ D.matrix
  targetHigh : 258 ≤ D.target
  movesHigh : 257 ≤ D.moves
  fieldsEnd : D.fields + (Spec.basisFields D.A).length ≤ H
  matrixEnd : D.matrix + m*n ≤ H
  targetEnd : D.target + m ≤ H
  movesEnd : D.moves + D.us.length*n ≤ H
  fields : WordsAt v D.fields (Spec.basisFields D.A)
  matrix : Edge.TableAt v D.matrix (clearedX D.A D.t)
  target : Edge.RowAt v D.target (clearedV D.A D.t)
  moves : CorrBatch.Rows v D.moves D.us
  valid : 0 < D.x ∧ 0 < D.y
  positive : 0 < D.q

theorem Inputs.high (h : Inputs D H v) : 258 ≤ H :=
  h.fieldsHigh.trans ((Nat.le_add_right ..).trans h.fieldsEnd)

theorem Inputs.keep (h : Inputs D H v) (fr : Kept H v a) : Inputs D H a := by
  refine { h with fields := ?_, matrix := FlagBank.table h.matrix h.matrixHigh h.matrixEnd fr.before,
                  target := ?_, moves := h.moves.keep ?_ }
  · intro i
    have := h.fieldsEnd
    have := h.fieldsHigh
    exact (fr _ (by omega) (by omega)).trans (h.fields i)
  · intro i
    have := h.targetEnd
    have := h.targetHigh
    exact (fr _ (by omega) (by omega)).trans (h.target i)
  · intro i lo hi
    exact fr i (h.movesHigh.trans lo) (hi.trans_le h.movesEnd)

/-- Register convention before the first adapter. -/
structure Entry (D : Data m n) (H : ℕ) (s : State) : Prop where
  inputs : Inputs D H s.mem
  src : Spill.snapshot sources s.mem = D.words
  free : s.mem 113 = (H:ℤ)
  clean : Guest.Clean H s.mem
  live : s.halted = false

theorem Entry.source (h : Entry D H s) :
    s.mem 160 = (m:ℤ) ∧ s.mem 161 = (n:ℤ) ∧ s.mem 180 = (D.fields:ℤ) ∧
    s.mem 181 = (D.matrix:ℤ) ∧ s.mem 182 = (D.target:ℤ) ∧ s.mem 183 = (D.moves:ℤ) ∧
    s.mem 184 = (D.us.length:ℤ) ∧ s.mem 165 = (D.d:ℤ) ∧ s.mem 166 = (D.a:ℤ) ∧
    s.mem 171 = (D.x:ℤ) ∧ s.mem 172 = (D.y:ℤ) ∧
    s.mem 185 = denominator D.A D.t ∧ s.mem 186 = D.b ∧ s.mem 187 = D.q := by
  simpa [Spill.snapshot,sources,Data.words] using h.src

/-- Persistent data at the forest boundary. -/
structure Stored (D : Data m n) (H : ℕ) (v : Memory) : Prop where
  inputs : Inputs D H v
  pointer : v 148 = (H:ℤ)
  words : WordsAt v H D.words

theorem Stored.keep (h : Stored D H v) (fr : Kept B v a) (le : H+14 ≤ B)
    (reg : a 148 = v 148) : Stored D H a := by
  refine ⟨h.inputs.keep (fun i lo hi => fr i lo (by omega)),reg.trans h.pointer,?_⟩
  intro i
  have hi : i.val < 14 := i.isLt
  have := h.inputs.high
  exact (fr _ (by omega) (by omega)).trans (h.words i)

structure Installed (D : Data m n) (H : ℕ) (P : Program) (s z : State) : Prop where
  entry : Entry D H s
  paid : Paid P H D.width saveOps (saveWrites H) s z
  stored : Stored D H z.mem
  free : z.mem 113 = ((H+14:ℕ):ℤ)
  clean : Guest.Clean (H+14) z.mem
  high : Kept H s.mem z.mem
  bank : ∀ i, 140 ≤ i → i ≤ 199 → i ≠ 148 → z.mem i = s.mem i

theorem install (h : Entry D H s) (site : Guest.Placed P s.pc save) :
    ∃ z, Installed D H P s z := by
  have high := h.inputs.high
  have fit : Spill.Fits .save H sources s.mem D.width := by
    intro i hi
    apply D.word_fit
    rw [← h.src]
    exact List.mem_map.mpr ⟨_,List.getElem_mem hi,rfl⟩
  obtain ⟨z,r,order,ptr,top⟩ := save_run high h.free fit h.live site
  have fr := r.cert.frame
  have keep : Kept H s.mem z.mem := fun i lo hi => fr _ (by rw [mem_save]; omega)
  have words := Spill.saved_iff.mp order
  rw [h.src] at words
  refine ⟨z,h,r,⟨h.inputs.keep keep,ptr,words⟩,top,?_,keep,?_⟩
  · intro i hi
    exact (fr i (by rw [mem_save]; omega)).trans (h.clean i (by omega))
  · intro i lo hi ne
    exact fr i (by rw [mem_save]; omega)

#print axioms Entry.source
#print axioms Stored.keep
#print axioms install

end CVPRelease.RootReturn
