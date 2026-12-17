import ExactCVP.ReleasePivotUseSource

/-!
# Starting from the header-stripped rational fields and signed suffix
-/

namespace CVPRelease.PivotUse

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (addr Stored)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
local notation "widthOf" => LinftySVP.Algorithm.bits
local notation "Mem" => LinftySVP.Algorithm.Memory
open Edge (FitsTable TableAt)

open LinftySVP.Layered.Main.Impl.ReduceBasis.Completion (Layout Ports magnitude requiredWidth)
open Pivot (active input pivot readPivot)
open LinftySVP.Algorithm renaming State → RamState, Program → Prog, run → ramRun
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
variable {W : Window} {p q d m n w : ℕ} {s u : Mem}
    {i : Fin n} {z : Fin (n-i.val) → ℤ} {l : Layout W (active z)}
    {X : Matrix (Fin m) (Fin n) ℤ} {B : Spec.Basis m n} {D : ℚ}

open CVPBase.Distance (denominator)
open Pivot.Scan (Loaded)
variable {src f : ℕ} {t : Fin m → ℚ}

def fullText : Text := .seq DenomRAM.denomText fromSourceText
def fullTicks (m n : ℕ) (z : Fin w → ℤ) :=
  DenomRAM.ticks (m*n+m) + (scanTicks z + applyTicks m n)
noncomputable def fullWrites {a : ℕ} (l : Layout W a) (q p d m n : ℕ) :=
  DenomRAM.writes q (m*n+m) ∪
    (Pivot.Scan.footprint l.vec l.mat a ∪ applyWrites p d m n)

/-- Only the live inputs have to survive each preceding stage. In
particular the target slice is dead once clearing is complete. -/
structure FullLayout {a : ℕ} (l : Layout W a) (f src q p d m n k : ℕ) : Prop where
  clear : DenomRAM.Layout W f q (m*n+m)
  use : SourceLayout l q p d m n
  suffix : apart src k q (m*n+m)

theorem after_clear (lay : FullLayout l f src q p d m n (n-i.val))
    (args : Args q p d m i s) (load : Loaded l src s)
    (fr : SameOutside (DenomRAM.writes q (m*n+m)) s u) :
    Args q p d m i u ∧ Loaded l src u := by
  have := lay.clear.dstLow
  have keep (x : ℕ) (lo : 49 < x) (hi : x < 210) :=
    fr x (by rw [DenomRAM.mem_writes]; omega)
  refine ⟨⟨⟨(keep 200 (by decide) (by decide)).trans args.header.dim,
    (keep 201 (by decide) (by decide)).trans args.header.cut,
    (keep 202 (by decide) (by decide)).trans args.header.dst⟩,
    (keep 203 (by decide) (by decide)).trans args.rows,
    (keep 204 (by decide) (by decide)).trans args.left,
    (keep 205 (by decide) (by decide)).trans args.dst⟩,
    ⟨load.above,load.sep,(keep 50 (by decide) (by decide)).trans load.rank,
     (keep 51 (by decide) (by decide)).trans load.vec,
     (keep 52 (by decide) (by decide)).trans load.mat,
     (keep 53 (by decide) (by decide)).trans load.ptr,?_⟩⟩
  intro j
  have := load.above
  have sep := lay.suffix
  unfold apart at sep
  exact (fr _ (by rw [DenomRAM.mem_writes]; omega)).trans (load.entry j)

/-- The actual positive scale survives in 220. The integer entries can
be read back individually or as a matrix for a subsequent call. -/
structure Result (q p d : ℕ) (B : Spec.Basis m n) (t : Fin m → ℚ)
    (i : Fin n) (z : Fin (n-i.val) → ℤ) (u : Mem) : Prop where
  out : Updated q p d (Spec.cvpBits B t).length (denominator B t) B (cleared B t) i z u
  den : u 220 = (denominator B t : ℤ)
  pos : 0 < u 220

theorem Result.unscale (out : Result q p d B t i z u) (r : Fin m) (j : Fin n) :
    (u (addr d n r.val j.val) : ℚ) / (u 220 : ℚ) = FlagStep.update B i (pivot z) r j := by
  rw [out.out.scaled, out.den, Int.cast_natCast]
  exact mul_div_cancel_left₀ _ (GramScale.pos B t).ne'

/-- Clear, scan, complete, expand and multiply in one fixed text. -/
theorem full_run (lay : FullLayout l f src q p d m n (n-i.val))
    (args : Args q p d m i s) (load : Loaded l src s) (hz : z ≠ 0)
    (desc : DenomRAM.Args f q (m*n+m) s) (fields : WordsAt s f ((Input.fields B t).drop 2))
    (wide : totalWidth n (Spec.cvpBits B t).length z ≤ W.width) :
    Runs W fullText s (fullTicks m n z) (fullWrites l q p d m n) (Result q p d B t i z) := by
  have clearWidth : (Spec.cvpBits B t).length ≤ W.width := by unfold totalWidth at wide; omega
  apply (DenomRAM.public_run lay.clear desc fields clearWidth).seq
  intro v fr prepared
  obtain ⟨args',load'⟩ := after_clear lay args load fr
  have cap : totalWidth n (Spec.cvpBits B t).length z ≤ (W.env 0).width := by
    simp only [Window.env]
    omega
  apply (prepared_run lay.use args' load' hz prepared.2.1 cap).result
  intro y fy result
  have keep : y 220 = v 220 := by
    have := l.above
    have := l.matrixAbove
    have := lay.use.block.above
    have := lay.use.mul.output.high
    apply fy
    simp [Pivot.Scan.footprint,Pivot.Scan.area,LinftySVP.Layered.Main.Impl.ReduceBasis.Completion.writes,
      applyWrites,area,show ctl = 256 from rfl]
    omega
  exact ⟨result,keep.trans prepared.2.1.exactDen,by rw [keep]; exact prepared.2.1.positive⟩

theorem full_placed {P : Prog} {x : RamState}
    (lay : FullLayout l f src q p d m n (n-i.val))
    (args : Args q p d m i x.mem) (load : Loaded l src x.mem) (hz : z ≠ 0)
    (desc : DenomRAM.Args f q (m*n+m) x.mem)
    (fields : WordsAt x.mem f ((Input.fields B t).drop 2))
    (wide : totalWidth n (Spec.cvpBits B t).length z ≤ W.width)
    (live : x.halted = false) (here : At P x.pc (fragment ctl (lowered fullText) x.pc)) :
    ∃ y k, Returned W P x y fullText k (fullTicks m n z) (fullWrites l q p d m n)
      (Result q p d B t i z) :=
  place (full_run lay args load hz desc fields wide) live here

theorem full_coinFree : RSA.Machine.Primitives.coinFree (lowered fullText) = true :=
  coinFree_seq DenomRAM.clean fromSource_coinFree

#print axioms fullText
#print axioms fullTicks
#print axioms Result.unscale
#print axioms full_run
#print axioms full_placed
#print axioms full_coinFree
end CVPRelease.PivotUse
