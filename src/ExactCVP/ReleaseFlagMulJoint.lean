import ExactCVP.ReleaseFlagMulBridge

/-!
# Joint physical change of basis

One fixed text writes the rectangular product, copies the target,
and accumulates the change matrix. Its frame is valid throughout
execution. No bounds on the old scratch or output words are used.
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

/-- The ordinary row-major multiplier is used unchanged on U and V. -/
def suffixText : Text := .seq (block bridge) PivotUse.mulText

def text : Text := .seq basisText suffixText

def program (pc : ℕ) : Prog := fragment ctl (lowered text) pc

def ticks (m n : ℕ) := basisTicks m n + (8 + PivotUse.mulTicks n n)

/-- The two dot loops each sum n products. -/
def width (n wx wu wv : ℕ) := productWidth n (max wx wu) wv

theorem ticks_eq (m n : ℕ) :
    ticks m n = n*(m+n)*(14*n+13) + 12*m + 18*n + 44 := by
  rw [ticks, basis_ticks, PivotUse.mul_ticks]
  ring

theorem coinFree : RSA.Machine.Primitives.coinFree (lowered text) = true :=
  coinFree_seq basis_coinFree (coinFree_seq (by decide +kernel) PivotUse.mul_coinFree)

/-- Both products and the next allocation address in the same returned memory. -/
structure Result (x a b d wx wu wv : ℕ) (X : Data m n) (y : Column m)
    (U V : Tiny.Change n) (s u : Mem) : Prop where
  inputs : Input x a b d X y U V u
  packed : GramRAM.Packed u d (GramRebase.multiply X V) y
  stored : Stored u (square d m n) (U * V)
  small : GramRAM.Small (productWidth n wx wv) (GramRebase.multiply X V) y
  fits : FitsTable (productWidth n wu wv) (U * V)
  ptr : u 216 = square d m n
  next : u 217 = frontier d m n
  kept : Preserved d (frontier d m n) s u

theorem Result.clean (h : Result x a b d wx wu wv X y U V s u) (old : Guest.Clean d s) :
    Guest.Clean (frontier d m n) u := h.kept.clean old

theorem suffix_run (l : Layout x a b d m n) (room : frontier d m n ≤ W.hi)
    (h : Input x a b d X y U V s) (ptr : s 216 = square d m n)
    (hu : FitsTable wu U) (hv : FitsTable wv V)
    (wide : productWidth n wu wv ≤ (W.env 0).width) :
    Runs W suffixText s (8 + PivotUse.mulTicks n n) (suffixWrites d m n)
      (fun u => Stored u (square d m n) (U*V) ∧ u 217 = frontier d m n) := by
  apply (bridge_run l room h ptr).seq
  intro t ft desc
  have sub : bridgeWrites ⊆ writes d m n :=
    Finset.Subset.trans (Finset.subset_union_left) (Finset.subset_union_right)
  have data := h.keep l (ft.mono sub)
  have lay := l.mul room
  apply (PivotUse.mul_run (X := U) (C := V) lay ⟨desc.1,data.prior,data.factor⟩ hu hv wide).result
  intro z fz out
  exact ⟨out.stored,(fz _ (Grid.outside lay.output (by decide) (by decide))).trans desc.2⟩

/-- A compositional contract in a caller-supplied window with explicit footprint. -/
theorem run (l : Layout x a b d m n) (room : frontier d m n ≤ W.hi)
    (h : Input x a b d X y U V s) (hx : GramRAM.Small wx X y)
    (hu : FitsTable wu U) (hv : FitsTable wv V) (wide : width n wx wu wv ≤ (W.env 0).width) :
    Runs W text s (ticks m n) (writes d m n) (Result x a b d wx wu wv X y U V s) := by
  have wx' : productWidth n wx wv ≤ (W.env 0).width := by
    unfold width productWidth at wide
    unfold productWidth
    omega
  have wu' : productWidth n wu wv ≤ (W.env 0).width := by
    unfold width productWidth at wide
    unfold productWidth
    omega
  apply (basis_run (l.basis room) h.toBasisInput hx hv wx').seq
  intro t ft basis
  have data := h.keep l (ft.mono Finset.subset_union_left)
  apply (suffix_run l room data basis.ptr hu hv wu').result
  intro z fz prod
  have fr := ft.union_trans fz
  have high := l.high
  have ptr : z 216 = square d m n :=
    (fz _ (by rw [mem_suffixWrites]; unfold square; omega)).trans basis.ptr
  have packed := keep_packed (u := z) basis.packed fun i lo hi =>
    fz i (by rw [mem_suffixWrites]; omega)
  exact ⟨h.keep l fr,packed,prod.1,basis.width,Dot.result_width hu hv,ptr,prod.2,preserved high fr⟩

/-- The exact same execution witnesses the prefix, the time bound and the postcondition. -/
theorem placed {P : Prog} {r : RamState}
    (l : Layout x a b d m n) (room : frontier d m n ≤ W.hi)
    (h : Input x a b d X y U V r.mem) (hx : GramRAM.Small wx X y)
    (hu : FitsTable wu U) (hv : FitsTable wv V) (wide : width n wx wu wv ≤ (W.env 0).width)
    (live : r.halted = false) (here : At P r.pc (program r.pc)) :
    ∃ z k, Returned W P r z text k (ticks m n) (writes d m n)
      (Result x a b d wx wu wv X y U V r.mem) :=
  PivotUse.place (run l room h hx hu hv wide) live here

/-- Every reachable state through return retains all three sources, the header,
the caller's reserved bank, and any clean tail past the new frontier. -/
theorem during {P : Prog} {r z v : RamState} {k i : ℕ}
    (l : Layout x a b d m n) (h : Input x a b d X y U V r.mem)
    (ret : Returned W P r z text k (ticks m n) (writes d m n)
      (Result x a b d wx wu wv X y U V r.mem)) (hi : i ≤ k)
    (reach : v ∈ (ramRun P i r).support) :
    v.halted = false ∧ Input x a b d X y U V v.mem ∧ Preserved d (frontier d m n) r.mem v.mem ∧
    (Guest.Clean d r.mem → Guest.Clean (frontier d m n) v.mem) := by
  obtain ⟨fr,live⟩ := ret.during i hi v reach
  have kept := preserved l.high fr
  exact ⟨live,h.keep l fr,kept,kept.clean⟩

#print axioms suffixText
#print axioms text
#print axioms program
#print axioms coinFree
#print axioms ticks_eq
#print axioms Result.clean
#print axioms suffix_run
#print axioms run
#print axioms placed
#print axioms during

end CVPRelease.FlagMul

