import ExactCVP.ReleaseFlagMulCopy

/-!
# The complete packed-array pass

The write set shows the first pass can run on arbitrary old destination
contents, including a nonzero tail. Both this pass and the joint call
also transport a clean tail whenever one is present.
-/

namespace CVPRelease.FlagMul

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (addr Stored)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Data Column)
open Edge (FitsTable TableAt RowAt)
open PivotUse
local notation "Mem" => LinftySVP.Algorithm.Memory
local notation "widthOf" => LinftySVP.Algorithm.bits

open LinftySVP.Algorithm renaming State → RamState, Program → Prog, run → ramRun
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {W : Window} {m n x a b d wx wu wv : ℕ} {s u : Mem}
    {X : Data m n} {y : Column m} {U V : Tiny.Change n}

/-- Memory guarantees for a write between two frontiers. -/
structure Preserved (d e : ℕ) (s u : Mem) : Prop where
  order : d ≤ e
  reserved : ∀ i, 240 ≤ i → i < 256 → u i = s i
  below : ∀ i, 257 ≤ i → i < d → u i = s i
  above : ∀ i, e ≤ i → u i = s i

theorem Preserved.clean {e : ℕ} (h : Preserved d e s u) (old : Guest.Clean d s) :
    Guest.Clean e u :=
  fun i hi => (h.above i hi).trans (old i (h.order.trans hi))

theorem basis_preserved (high : 257 < d) (fr : SameOutside (basisWrites d m n) s u) :
    Preserved d (square d m n) s u := by
  have le : d ≤ square d m n := Nat.le_add_right ..
  refine ⟨le, ?_, ?_, ?_⟩
  · intro i lo hi
    exact fr _ (by rw [mem_basisWrites]; omega)
  · intro i lo hi
    exact fr _ (by rw [mem_basisWrites]; omega)
  · intro i hi
    exact fr _ (by rw [mem_basisWrites]; omega)

/-- The input descriptors, both inputs and register 216 are live at return. -/
structure BasisResult (x b d wx wv : ℕ) (X : Data m n) (y : Column m) (V : Tiny.Change n)
    (s u : Mem) : Prop where
  inputs : BasisInput x b d X y V u
  packed : GramRAM.Packed u d (GramRebase.multiply X V) y
  width : GramRAM.Small (productWidth n wx wv) (GramRebase.multiply X V) y
  ptr : u 216 = square d m n
  kept : Preserved d (square d m n) s u

def basisText : Text := .seq (block prepare) (.seq Columns.text Copy.text)

def basisProgram (pc : ℕ) : Prog := fragment ctl (lowered basisText) pc

def basisTicks (m n : ℕ) := 6 + (Columns.ticks m n + Copy.ticks m)

theorem basis_ticks (m n : ℕ) :
    basisTicks m n = n*(m*(14*n+13)+9) + 12*m + 29 := by
  rw [basisTicks, Columns.ticks_eq, Copy.ticks_eq]
  ring

theorem basis_coinFree : RSA.Machine.Primitives.coinFree (lowered basisText) = true :=
  coinFree_seq (by decide +kernel) (coinFree_seq Columns.coinFree Copy.coinFree)

/-- No input word in the accumulator matrix is needed for this subroutine. -/
theorem basis_run (lay : BasisLayout W x b d m n) (h : BasisInput x b d X y V s)
    (hx : GramRAM.Small wx X y) (hv : FitsTable wv V)
    (wide : productWidth n wx wv ≤ (W.env 0).width) :
    Runs W basisText s (basisTicks m n) (basisWrites d m n) (BasisResult x b d wx wv X y V s) := by
  apply (prepare_run lay h).seq_same
  intro t ft regs
  have data := h.keep lay ft
  have sub : area d n m ∪ area (d+n*m) 1 m ⊆ basisWrites d m n :=
    Finset.union_subset (columns_sub ..) (target_sub ..)
  refine Read.widen ?_ sub le_rfl
  apply (Columns.run lay data regs.stride hx.1 hv wide).seq
  intro v fv cols
  have keep := ft.trans (fv.mono (columns_sub ..))
  have regs' := regs.keep lay.space fv
  have small : wx ≤ (W.env 0).width := by unfold productWidth at wide; omega
  apply (Copy.run lay (h.keep lay keep) regs' hx.2 small).result
  intro z fz last
  have final := keep.trans (fz.mono (target_sub ..))
  have colOut := keep_table cols lay.high (p := d+n*m) (Or.inl le_rfl) fz
  exact ⟨h.keep lay final, GramRAM.packed_iff.mpr ⟨colOut,last⟩, packed_width hx hv,
    (regs'.keep lay.target fz).square, basis_preserved lay.high final⟩

theorem basis_placed {P : Prog} {r : RamState} (lay : BasisLayout W x b d m n)
    (h : BasisInput x b d X y V r.mem) (hx : GramRAM.Small wx X y) (hv : FitsTable wv V)
    (wide : productWidth n wx wv ≤ (W.env 0).width)
    (live : r.halted = false) (here : At P r.pc (basisProgram r.pc)) :
    ∃ z k, Returned W P r z basisText k (basisTicks m n) (basisWrites d m n)
      (BasisResult x b d wx wv X y V r.mem) :=
  place (basis_run lay h hx hv wide) live here

#print axioms basisText
#print axioms basisProgram
#print axioms Preserved.clean
#print axioms basis_ticks
#print axioms basis_coinFree
#print axioms basis_run
#print axioms basis_placed

end CVPRelease.FlagMul

