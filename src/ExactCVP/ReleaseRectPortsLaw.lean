import ExactCVP.ReleaseRectPortsExtracted

/-!
# Exact observation at a later rectangular call

All three indices, both ordered pairs of IDs and the coefficient answer
are read back from the same return memory. The bases for the observation
come from the decoder header. No port is assumed live across search.
-/

namespace CVPRelease.RectPorts

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)
open RectSetup (Bank Ports Space Raw Payload)
open Split (IntTable)
open LabelMaterial (Pairs)
open Twice (Cleared Pair selectPairs keepRows)
open Spec (Coeff)
open DualDedup (rows payload advance finish)
open RecoverRows (Region)
open CVP.Parameters (Schedule Fits)
open CVP.Parameters renaming block → exponent
open CVP.Checks.AVW.Vectors (TripleIndex)
open CVPRelease.Flow
open RecoverRows (Answer)
open Twice (prepare pairsLaw)
open Spec (Basis)

variable {p : Bank} {n a b v m q : ℕ} {s u z : Memory} {W : Window}
  {C : Twice.Cleared m n} {D : RecoverRows.Arrays n a b q}
  {R : Twice.Tables n a b v} {h : Spec.Coeff n} {H Z : Program} {t y : State}
variable {x : Sources} {F G r j : ℕ} {A : IntTable q n} {Y : IntTable v n}
  {ids : Pairs r q} {ps raw : List (Pair n)} {ys : List (Coeff n)}
  {d : Coeff n} {all : Pairs raw.length q} {B : GroupSlice.Bases}
variable {plan : Schedule} {T : ℕ → ℕ} {K : ℕ} {ρ δ : ℝ} {w : State}
  {M : Basis m n} {target left right : Fin m → ℚ}
  {ν : PMF (Exit (Answer a b v n))}

def readPair (s : Memory) (base i : ℕ) : ℕ × ℕ :=
  ((s (base + i*2)).toNat, (s (base + i*2+1)).toNat)

def observe (n : ℕ) (s : Memory) :=
  (Rectangle.read s, readPair s (s 260).toNat (s 142).toNat,
   readPair s (s 261).toNat (s 143).toNat, Edge.rowView s (s 264).toNat n)

def decoded (D : RecoverRows.Arrays n a b q) (x : Answer a b v n) :=
  let i := x.1
  let w := D.mid i.1
  let z := D.diff i.2.1
  (Rectangle.indices i, (w.1.val, w.2.val), (z.1.val, z.2.val), x.2)

theorem observe_eq {e : Exit (Answer a b v n)} (o : RectSetup.Result Z p C D R h t e) :
    observe n e.state.mem = decoded D e.value := by
  have selected := o.selected
  have head := o.header
  have answer : Edge.rowView e.state.mem p.free n = e.value.2 := o.read
  simp only [observe, decoded, Rectangle.read, Rectangle.indices, selected.x, selected.y,
    selected.z, head.mid, head.diff, head.dst, Int.toNat_natCast, readPair, Bank.decoder,
    (o.data.mid _).1, (o.data.mid _).2, (o.data.diff _).1, (o.data.diff _).2, answer]

/-- Joint physical law including the two pairs of original row indices.
There is no requirement that the two projected orders agree. -/
theorem observed (e : RectSetup.Complete H Z T plan K p C D R h t ν) :
    ν.map (fun y => observe n y.state.mem) =
      (((R.input C h).search (Nat.two_pow_pos (exponent n))).law Z T).map
        (fun i => decoded D (RecoverRows.answer R h i)) := by
  have trans := congrArg (PMF.map (decoded D)) e.joint
  rw [PMF.map_comp, PMF.map_comp] at trans
  exact (Repeat.map_on (fun y hy => observe_eq (e.result y hy))).trans trans

/-- Exposes the actual array views of the installed bank, independent of
any subsequent use of the low ports. -/
theorem Return.arrays (e : Return H p C D R h t y) :
    e.raw.physical.data = D ∧ e.raw.physical.data.mid = D.mid ∧
    e.raw.physical.data.diff = D.diff :=
  ⟨e.raw.data_eq, congrArg RecoverRows.Arrays.mid e.raw.data_eq,
    congrArg RecoverRows.Arrays.diff e.raw.data_eq⟩

/-- The two laws and the physical segment use one distribution. -/
structure Joint (H Z : Program) (T : ℕ → ℕ) (plan : Schedule) (K : ℕ)
    (p : Bank) (C : Cleared m n) (D : RecoverRows.Arrays n a b q)
    (R : Twice.Tables n a b v) (h : Coeff n) (t : State)
    (ν : PMF (Exit (Answer a b v n))) : Prop where
  complete : RectSetup.Complete H Z T plan K p C D R h t ν
  observed : ν.map (fun y => observe n y.state.mem) =
    (((R.input C h).search (Nat.two_pow_pos (exponent n))).law Z T).map
      (fun i => decoded D (RecoverRows.answer R h i))
  indices : ν.map (fun y => RecoverRows.observe p.decoder n y.state.mem) =
    (((R.input C h).search (Nat.two_pow_pos (exponent n))).law Z T).map
      (fun i => (Rectangle.indices i, R.decode h i))

/-- The result at any later call site. In particular the old contents of
22 and the caller's eventual spill locations are irrelevant. -/
theorem later_pairs {P : Program}
    (fit : Fits plan ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ N : ℕ, 2 ≤ N → (T N : ℝ) ≤ K * (N : ℝ) ^ (3 - δ))
    (M : Basis m n) (target left right : Fin m → ℚ) (h : Coeff n)
    (ps : List (Pair n)) (ys : List (Coeff n)) (pos : 0 < ps.length) (hy : 0 < ys.length)
    (running : w.halted = false) (well : WellFormed w)
    (here : Guest.Placed H w.pc (RectSetup.program w.pc Z)) :
    let C := prepare M target left right
    let R := RectSetup.rectangle C h ps ys pos hy
    let a := (keepRows (C.midRow h) ps).length
    let b := (keepRows C.diffRow ps).length
    ∀ {D : RecoverRows.Arrays n a b q}, Return P p C D R h t y →
      (∀ i, 120 ≤ i → i < 134 → w.mem i = y.mem i) →
      (∀ i ∈ words p n a b ys.length m q, w.mem i = y.mem i) →
      Guest.Clean p.free w.mem →
      Raw p C D R h w.mem ∧ ∃ ν, Joint H Z T plan K p C D R h w ν ∧
        ν.map (fun e => some (RecoverRows.read p.decoder n e.state.mem)) =
          pairsLaw M h target left right (Nat.two_pow_pos (exponent n)) ps ys Z T := by
  intro C R a b D ret low saved tail
  have raw := ret.later low saved tail
  obtain ⟨ν, part, law⟩ := RectSetup.execute_pairs fit calls rate M target left right h
    ps ys pos hy running well here raw
  exact ⟨raw, ν, ⟨part, observed part, part.observed⟩, law⟩

#print axioms observe_eq
#print axioms observed
#print axioms Return.arrays
#print axioms later_pairs

end CVPRelease.RectPorts
