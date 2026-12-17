module

public import LinftySVP.Layered.Impl.Kit
public import LinftySVP.Algorithm.LeafR03PhysicalVisitPrefixCore
public import RSA.Skeleton.Data
public import RSA.Machine.Primitives.Program

/-! Shared register and memory interface for RAM kernels.
A fragment is a `Kernel`: a fixed text equipped with its refinement and resource bounds. -/

@[expose] public section

namespace RSA.RAM.Lib

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.Machine.Primitives (coinFree)

/-- A read-only buffer: base address and contents. -/
structure Buf where
  p  : ℕ
  xs : List ℤ

/-- `xs` is stored at `p, p+1, …`. -/
def WordsAt (m : Memory) (p : ℕ) (xs : List ℤ) : Prop :=
  ∀ i : Fin xs.length, m (p + i.val) = xs.get i

/-- Pointer registers `200, 201, …` hold the given addresses. -/
def PtrsAt (m : Memory) (ps : List ℕ) : Prop :=
  ∀ i : Fin ps.length, m (200 + i.val) = (ps.get i : ℤ)

/-- The address range `[p, p+n)`. -/
def rg (p n : ℕ) : Finset ℕ := Finset.Ico p (p + n)

/-- The ranges `[p, p+n)` and `[q, q+l)` are disjoint. -/
def apart (p n q l : ℕ) : Prop := p + n ≤ q ∨ q + l ≤ p

/-- Scratch registers of library fragments (pointer registers 200–255 and 0–19 are not scratch). -/
def temps : Finset ℕ := Finset.Ico 20 200 ∪ ({256} : Finset ℕ)

/-- Every write of the first `k` steps of the placed text lands in `E`. -/
def PrefixIn (t : Text) (m : Memory) (k : ℕ) (E : Finset ℕ) : Prop :=
  ∀ (P : Program) (s : State), s.mem = m → s.halted = false →
    At P s.pc (fragment ctl (lowered t) s.pc) → WritePrefix P s k E

/-- Run judgement of a library fragment for one logical input. -/
def Local (t : Text) (src : List Buf) (dst tmp cap : ℕ) (ys : List ℤ) (ticks wide : ℕ) : Prop :=
  let ps := src.map Buf.p ++ [dst, tmp]
  let E := temps ∪ rg dst ys.length ∪ rg tmp cap
  ps.length ≤ 56 → 257 < dst → 257 < tmp → apart dst ys.length tmp cap →
  (∀ a ∈ src, 257 < a.p ∧ apart a.p a.xs.length dst ys.length ∧ apart a.p a.xs.length tmp cap) →
  ∀ w : Window, dst + ys.length ≤ w.hi → tmp + cap ≤ w.hi →
    (∀ a ∈ src, a.p + a.xs.length ≤ w.hi) → wide ≤ w.width →
    ∀ m : Memory, PtrsAt m ps → (∀ a ∈ src, WordsAt m a.p a.xs) →
      ∃ u k, Steps w t m u k ∧ k ≤ ticks ∧ WordsAt u dst ys ∧ SameOutside E m u ∧
        PrefixIn t m k E

/-- A library fragment: fixed text, its static constants, and its run law for every input. -/
structure Kernel {α : Type} (inputs : α → List (List ℤ)) (output : α → List ℤ)
    (meter wordMeter : α → ℕ) where
  text  : Text
  clean : coinFree (lowered text) = true
  cells : ℕ
  kt    : ℕ
  kw    : ℕ
  run   : ∀ x (src : List Buf) (dst tmp : ℕ), src.map Buf.xs = inputs x →
    Local text src dst tmp cells (output x) (kt * (meter x + 1)) (kw * (wordMeter x + 1) ^ 2)

/-! ## Word encodings of scalars, vectors and matrices -/

/-- A rational as two words: numerator, then (positive) denominator. -/
def qw (q : ℚ) : List ℤ := [q.num, (q.den : ℤ)]

abbrev ZM (m d : ℕ) := Matrix (Fin m) (Fin d) ℤ

/-- Integer matrix, row-major, one word per entry. -/
def zm {m d : ℕ} (A : ZM m d) : List ℤ := (List.ofFn fun i => List.ofFn (A i)).flatten

/-- Rational matrix, row-major, two words per entry. -/
def qm {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) : List ℤ :=
  (List.ofFn fun i => (List.ofFn fun j => qw (A i j)).flatten).flatten

def im {m d : ℕ} (A : ZM m d) : ℕ := RSA.Skeleton.polySize (zm A)
def vw {d : ℕ} (z : Fin d → ℤ) : List ℤ := List.ofFn z
def cw {d : ℕ} (xs : List (Fin d → ℤ)) : List ℤ := xs.flatMap fun z => vw z

/-- The zero meter: the step bound is the static constant `kt` of a fixed-shape instance. -/
def zt {α : Type} : α → ℕ := fun _ => 0

end RSA.RAM.Lib
