import ExactCVP.ReleaseRepresentScale

/-! # Returning text and memory contract for representative selection -/

namespace CVPRelease.Represent

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog
open Split (IntTable)
open StableLast (Area)

/-- Save n and the source before reusing the score descriptor. Read the
length and score base before overwriting either one. -/
def parityOps : Ops :=
  [.const r[23] 1,
   .mul r[202] r[211] r[23], .mul r[217] r[214] r[23],
   .mul r[210] r[215] r[23], .mul r[212] r[216] r[23],
   .mul r[211] r[230] r[23], .mul r[213] r[231] r[23],
   .mul r[214] r[232] r[23], .mul r[215] r[233] r[23],
   .mul r[216] r[234] r[23]]

/-- Move the original base to 218 before installing the dense destination.
The ID stream and its count come from 216 and 220. -/
def gatherOps : Ops :=
  [.const r[23] 1,
   .mul r[218] r[217] r[23], .mul r[219] r[202] r[23],
   .mul r[204] r[216] r[23], .mul r[22] r[220] r[23],
   .mul r[217] r[235] r[23]]

def selectText : Text :=
  .seq ScoreRAM.tableText (.seq (block parityOps) ParityKeys.text)

def copyText : Text := .seq (block gatherOps) DistinctRows.gather

/-- Fixed, returning program. No instruction depends on a dimension,
the number of winners or any data address. -/
def text : Text := .seq selectText copyText

def program (pc : ℕ) : Prog := LinftySVP.Algorithm.Structured.fragment ctl (lowered text) pc

theorem clean : coinFree (lowered text) = true := rfl
theorem select_size : (lowered selectText).size = 163 := rfl
theorem copy_size : (lowered copyText).size = 32 := rfl
theorem size : (lowered text).size = 195 := rfl
theorem program_length (pc : ℕ) : (program pc).length = 195 := by
  rw [program, LinftySVP.Algorithm.Structured.fragment_length, size]

def selectTicks (u m n : ℕ) := ScoreRAM.tableTicks u m n + (10 + ParityKeys.ticks u n)
def copyTicks (k n : ℕ) := 6 + DistinctRows.gatherTicks k n
def ticksFor (u m n k : ℕ) := selectTicks u m n + copyTicks k n
def ticks (u m n : ℕ) := ticksFor u m n u

def parityRegs : Finset ℕ := {23, 202, 210, 211, 212, 213, 214, 215, 216, 217}
def gatherRegs : Finset ℕ := {23, 218, 219, 204, 22, 217}

structure Bases where
  matrix : ℕ
  target : ℕ
  source : ℕ
  work : WinnerRAM.Bases
  dest : ℕ

/-- These three high ranges stay available to the caller. -/
def sources (B : Bases) (u m n : ℕ) :=
  rg B.matrix (m*n) ∪ rg B.target m ∪ rg B.source (u*n)

/-- Reserved address ranges. The actual write set below is sparse. -/
def scratch (B : Bases) (u n : ℕ) :=
  rg B.work.scores u ∪ rg B.work.keys u ∪ WinnerRAM.buffers B.work u (2^n)

structure Layout (W : Window) (B : Bases) (u m n : ℕ) : Prop where
  score : ScoreRAM.TableLayout W B.matrix B.target B.source B.work.scores m n u
  parity : ParityKeys.Layout W B.source B.work u n
  dest : Area W B.dest (u*n)
  free : Disjoint (sources B u m n) (scratch B u n ∪ rg B.dest (u*n))
  destFree : Disjoint (scratch B u n) (rg B.dest (u*n))

/-- Six more base addresses beyond the scoring descriptor. -/
structure Extra (B : Bases) (s : Mem) : Prop where
  keys : s 230 = (B.work.keys : ℤ)
  last : s 231 = (B.work.last : ℤ)
  winner : s 232 = (B.work.winner : ℤ)
  best : s 233 = (B.work.best : ℤ)
  out : s 234 = (B.work.out : ℤ)
  dest : s 235 = (B.dest : ℤ)

variable {u m n w k : ℕ} {W : Window} {B : Bases} {X : IntTable m n}
  {V : Fin m → ℤ} {xs : List (Spec.Coeff n)}

/-- Entry data. No writable word needs a prescribed value. -/
structure Input (B : Bases) (X : IntTable m n) (V : Fin m → ℤ)
    (xs : List (Spec.Coeff n)) (s : Mem) : Prop where
  table : ScoreRAM.TableInput B.matrix B.target B.source B.work.scores X V xs.get s
  extra : Extra B s

/-- The only payload bounds are on the three signed inputs. -/
structure Fits (w : ℕ) (X : IntTable m n) (V : Fin m → ℤ)
    (xs : List (Spec.Coeff n)) : Prop where
  matrix : Edge.FitsTable w X
  target : Edge.Fits w V
  rows : Edge.FitsTable w xs.get

theorem Fits.scores (h : Fits w X V xs) (wide : ScoreRAM.scoreWidth w m n ≤ W.width) :
    Edge.Fits W.width (ScoreRAM.scores X V xs.get) :=
  fun i => (ScoreRAM.score_bits h.matrix h.target (h.rows i)).trans wide

theorem Fits.coeff (h : Fits w X V xs) (wide : ScoreRAM.scoreWidth w m n ≤ W.width) :
    Edge.FitsTable W.width xs.get := by
  have hw : w ≤ W.width := by
    unfold ScoreRAM.scoreWidth ScoreRAM.dotWidth at wide
    omega
  exact fun i j => (h.rows i j).trans hw

theorem Layout.gather (h : Layout W B u m n) (hk : k ≤ u) :
    DistinctRows.GatherLayout W B.source B.work.out B.dest u k n := by
  have ids : rg B.work.out k ⊆ scratch B u n := by
    intro a ha
    apply Finset.mem_union_right
    rw [WinnerRAM.mem_buffers]
    rw [mem_rg] at ha
    exact .inr (by omega)
  have tail : rg B.dest (k*n) ⊆ rg B.dest (u*n) :=
    rg_subset le_rfl (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)
  exact ⟨h.parity.coeff,
    ⟨h.parity.win.out.high, (Nat.add_le_add_left hk _).trans h.parity.win.out.bound⟩,
    ⟨h.dest.high, (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _).trans h.dest.bound⟩,
    Disjoint.mono Finset.subset_union_right (tail.trans Finset.subset_union_right) h.free,
    Disjoint.mono ids tail h.destFree⟩

/-- Only the observed dictionary offsets and the occupied output prefixes. -/
def selectWrites (B : Bases) (xs : List (Spec.Coeff n)) (f : Fin xs.length → ℤ) :=
  ScoreRAM.tableWrites B.work.scores xs.length ∪
    (parityRegs ∪ ParityKeys.writes B.work xs f)

def copyWrites (B : Bases) (k n : ℕ) := gatherRegs ∪ DistinctRows.gatherWrites B.dest k n

noncomputable def writes (B : Bases) (X : IntTable m n) (V : Fin m → ℤ)
    (xs : List (Spec.Coeff n)) :=
  selectWrites B xs (ScoreRAM.scores X V xs.get) ∪ copyWrites B (ids X V xs).length n

#print axioms parityOps
#print axioms gatherOps
#print axioms selectText
#print axioms copyText
#print axioms text
#print axioms program
#print axioms ticks
#print axioms size
#print axioms clean
#print axioms program_length
#print axioms Layout.gather

end CVPRelease.Represent
