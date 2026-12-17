import ExactCVP.ReleaseHotSetupBill
import ExactCVP.ReleaseHotSetupRead

/-! # Exact clean frontier, supported instruction histories and list-call readback -/
namespace CVPRelease.HotSetup

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open ActualTags (queries bitLift)
open TapeRAM (Tape image)
open Edge (ExactRun)

open LinftySVP.Algorithm (WellFormed)
open WarmClear (readX readV scaleAt scoreBase)
open FlagImage (Stage)

variable {P : Program} {x z : State} {p F m n b : ℕ} {B : Basis m n} {t : Fin m → ℚ}
    {c : Bool} {w : Tape n} {μ : PMF (Flow.Exit (Tape n))}

/-- The last allocated word is always positive, including at rank zero. -/
theorem Output.last {s : Memory} (o : Output c p F b B t w s) :
    ∃ i, cursor c F m n = i+1 ∧ 0 < s i := by
  cases c
  · exact ⟨_, rfl, o.right.product.2.2⟩
  · have cache := (o.cached rfl).second
    exact ⟨_, (CacheRAM.end_eq (WarmClear.Caches.rightCache (shift F m n) m n) n).symm,
      cache.den.symm ▸ cache.positive⟩

theorem Returned.clean_iff (r : Returned c x p F b B t w z) (q : ℕ) :
    Guest.Clean q z.mem ↔ cursor c F m n ≤ q := by
  obtain ⟨i, endp, pos⟩ := r.result.last
  constructor
  · intro h
    by_contra! bad
    exact pos.ne' (h i (by omega))
  · exact fun h a ha => r.kept.clean a (h.trans ha)

/-- All supported exits have a real, fully charged instruction history.
The cut state a is fixed before the draw and is common to every history. -/
theorem Execution.receipts (h : Execution c P x p F b B t μ) (e : Entry p F B t x.mem) :
    ∃ a, ∀ u ∈ μ.support, ∃ v op,
      Receipt c P x a p F b B t u.value u.state u.ticks v op := by
  obtain ⟨a,y,j,path,rfl⟩ := h.paths
  refine ⟨a, ?_⟩
  intro u hu
  obtain ⟨w,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
  exact path.receipt e w

theorem Execution.well (h : Execution c P x p F b B t μ) (e : Entry p F B t x.mem)
    (u : Flow.Exit (Tape n)) (hu : u ∈ μ.support) : WellFormed u.state := by
  obtain ⟨a,y,j,path,rfl⟩ := h.paths
  obtain ⟨w,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
  obtain ⟨v,op,bill⟩ := path.receipt e w
  exact bill.last ▸ bill.well _ le_rfl (by unfold duration; omega)

/-- A denominator, the complete row-major scoring slice and all entries of the
column-major slice have explicit bit bounds independent of the realized tag. -/
def Small (q m n b : ℕ) (s : Memory) : Prop :=
  let k := WarmClear.Caches.mag m n b
  bits (s (scaleAt q m n)) ≤ k ∧
  (∀ i : Fin (m*n+m), bits (s (scoreBase q m n+i.val)) ≤ k) ∧
  GramRAM.Small k (readX s q m n) (readV s q m n)

structure Ready (c : Bool) (x : State) (p F b : ℕ) (B : Basis m n) (t : Fin m → ℚ)
    (w : Tape n) (z : State) : Prop extends Returned c x p F b B t w z where
  formed : WellFormed z
  clean_iff : ∀ q, Guest.Clean q z.mem ↔ cursor c F m n ≤ q
  bits_high : ∀ i ≥ F, bits (z.mem i) ≤ price c F m n b x.pc
  read : inspect z.mem m n = expected B t w
  shift_words : WordsAt z.mem (z.mem 218).toNat (List.ofFn (bitLift w))
  left : Side (z.mem 219).toNat B (queries B t w).1 z.mem
  right : Side (z.mem 232).toNat B (queries B t w).2 z.mem
  leftBits : Small (z.mem 219).toNat m n b z.mem
  rightBits : Small (z.mem 232).toNat m n b z.mem
  gram : c = true →
    Gram (z.mem 219).toNat (z.mem 233).toNat B (queries B t w).1 z.mem ∧
    Gram (z.mem 232).toNat (z.mem 234).toNat B (queries B t w).2 z.mem

theorem Execution.ready (h : Execution c P x p F b B t μ) (e : Entry p F B t x.mem)
    (fields : WarmTargets.Widths b B t) (rank : c = true → LinearIndependent ℚ B.col) :
    Stage P x (price c F m n b x.pc) (Draw.fairBits n) (Ready c x p F b B t) μ := by
  refine ⟨h.stage.segment, h.stage.law, ?_⟩
  intro u hu
  obtain ⟨r, paid⟩ := h.stage.post u hu
  have o := r.result
  obtain ⟨l, d⟩ := WarmClear.widths o.warm fields.matrix
  refine ⟨⟨r, h.well e u hu, r.clean_iff, ?_, o.inspect_eq, o.shift_words, o.sides.1, o.sides.2,
    ?_, ?_, fun hc => o.caches hc (rank hc)⟩, paid⟩
  · intro i hi
    rcases (QueryRAM.run_word (h.segment.physical _ hu) i).2 with old | cost
    · rw [old, e.clean _ hi]
      exact Nat.zero_le _
    · omega
  · rw [o.ptr.left, Int.toNat_natCast]
    exact o.left.output_bits l
  · rw [o.ptr.right, Int.toNat_natCast]
    exact o.right.output_bits d

#print axioms Returned.clean_iff
#print axioms Execution.receipts
#print axioms Execution.well
#print axioms Execution.ready
end CVPRelease.HotSetup
