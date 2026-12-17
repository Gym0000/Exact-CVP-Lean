import ExactCVP.ReleaseRectSetupResult

/-! # Recovering the typed coefficient array and both maps from memory -/
namespace CVPRelease.RectSetup

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)
open CVP.Parameters renaming block → exponent

open LabelMaterial (InRange readIds readIds_at)
open RecoverRows (PairAt)
variable {p : Bank} {n a b c d q : ℕ} {m u : Memory} {W : Window}
variable {C : Twice.Cleared d n} {D : RecoverRows.Arrays n a b q}
  {R : Twice.Tables n a b c} {h : Spec.Coeff n} {H Z : Program} {s t : State}

/-- Source IDs are signed words, with a separate validity proof for each
pair. The two table views here are mathematical interpretations. -/
def arrays (p : Bank) (n : ℕ) (m : Memory) (left : InRange m p.mid a q)
    (right : InRange m p.diff b q) : RecoverRows.Arrays n a b q :=
  ⟨Edge.tableView m p.coeff q n, readIds m p.mid a q left, readIds m p.diff b q right⟩

/-- Pointwise provenance. Each pair must resolve through the two IDs at
its own position, in order, to the indicated representative. -/
structure Physical (p : Bank) (q : ℕ) (C : Twice.Cleared d n)
    (R : Twice.Tables n a b c) (h : Spec.Coeff n) (m : Memory) : Prop where
  space : Space p n a b c d q
  ports : Ports p n a b c d m
  mid : ∀ i, PairAt m p.coeff q n (p.mid+i.val*2) (R.midPair i)
  diff : ∀ i, PairAt m p.coeff q n (p.diff+i.val*2) (R.diffPair i)
  other : Edge.TableAt m p.other R.other
  shift : Edge.RowAt m p.shift h
  x : Edge.TableAt m p.x (R.wRows C h)
  y : Edge.TableAt m p.y (R.zRows C)
  z : Edge.TableAt m p.z (R.vRows C h)
  clean : Guest.Clean p.free m

def Physical.data (e : Physical p q C R h m) : RecoverRows.Arrays n a b q :=
  arrays p n m (fun i => ⟨(e.mid i).1, (e.mid i).2.1⟩)
    (fun i => ⟨(e.diff i).1, (e.diff i).2.1⟩)

theorem Physical.represents (e : Physical p q C R h m) : RecoverRows.Represents e.data R := by
  constructor
  · intro i
    exact Prod.ext (funext (e.mid i).2.2.1) (funext (e.mid i).2.2.2)
  · intro i
    exact Prod.ext (funext (e.diff i).2.2.1) (funext (e.diff i).2.2.2)

theorem Physical.raw (e : Physical p q C R h m) : Raw p C e.data R h m := by
  have left : InRange m p.mid a q := fun i => ⟨(e.mid i).1, (e.mid i).2.1⟩
  have right : InRange m p.diff b q := fun i => ⟨(e.diff i).1, (e.diff i).2.1⟩
  exact ⟨e.space, e.ports, e.represents, ⟨fun _ _ => rfl, readIds_at left, readIds_at right,
    e.other, e.shift, e.x, e.y, e.z⟩, e.clean⟩

theorem Raw.physical (r : Raw p C D R h m) : Physical p q C R h m := by
  refine ⟨r.space, r.ports, ?_, ?_, r.data.other, r.data.shift,
    r.data.x, r.data.y, r.data.z, r.clean⟩
  · intro i
    simp only [PairAt, (r.data.mid i).1, (r.data.mid i).2, Int.toNat_natCast, ← r.represents.mid]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, r.data.coeff _, r.data.coeff _⟩
  · intro i
    simp only [PairAt, (r.data.diff i).1, (r.data.diff i).2, Int.toNat_natCast, ← r.represents.diff]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, r.data.coeff _, r.data.coeff _⟩

theorem Raw.data_eq (r : Raw p C D R h m) : r.physical.data = D := by
  have x : r.physical.data.X = D.X := funext fun i => funext (r.data.coeff i)
  have mid : r.physical.data.mid = D.mid := by
    funext i
    apply Prod.ext <;> apply Fin.ext <;>
      simp [Physical.data, arrays, readIds, (r.data.mid i).1, (r.data.mid i).2]
  have diff : r.physical.data.diff = D.diff := by
    funext i
    apply Prod.ext <;> apply Fin.ext <;>
      simp [Physical.data, arrays, readIds, (r.data.diff i).1, (r.data.diff i).2]
  change RecoverRows.Arrays.mk r.physical.data.X r.physical.data.mid r.physical.data.diff = D
  rw [x, mid, diff]

/-- A launch with no auxiliary coefficient table or ID map supplied. -/
theorem from_memory (e : Physical p q C R h s.mem) (live : s.halted = false)
    (well : WellFormed s) (here : Guest.Placed H s.pc (code s.pc)) :
    ∃ t, Return H p C e.data R h s t ∧
      RecoverRows.Start (p.search n) (rowWidth C R h) (sizeBound p n a b c d)
        C p.decoder (coeffWidth e.data R h) e.data R h t := by
  obtain ⟨t, ret⟩ := placed e.raw live well here
  exact ⟨t, ret, ret.ready⟩

#print axioms arrays
#print axioms Physical.data
#print axioms Physical.raw
#print axioms Raw.data_eq
#print axioms from_memory

end CVPRelease.RectSetup
