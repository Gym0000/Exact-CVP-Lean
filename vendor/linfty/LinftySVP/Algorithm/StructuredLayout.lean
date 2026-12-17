module

public import LinftySVP.Algorithm.Structured

@[expose] public section


/-!
# Named direct registers for structured RAM programs

`Allocation` numbers a fixed finite set of source names, without using choice.
`Allocation.fin` is the default layout; `Allocation.ofEquiv` accepts an explicit
enumeration for more descriptive names. `Allocation.sum` gives independently
written source fragments separate banks automatically. `Stmt.inline` uses the
same names and bank when intentional parameter/result sharing is desired.

Lowering and register renaming are compile-time operations on finite syntax.
The executable leaves are exactly the closed primitive algebra of `Structured`.
No arbitrary Lean computation is an executable leaf. Loops remain run-time loops.

The compiler reserves `Allocation.limit` after the entire direct-register bank,
including names not used by the current fragment. The allocation and disjointness
theorems cover direct registers only. Indirect loads and stores retain the RAM
pointer semantics; heap ranges, pointer nonnegativity, indirect writes to the
control cell, and caller-live heap data still need genuine representation/frame
invariants. This module does not relocate independently halting machine programs.
-/

namespace LinftySVP.Algorithm.Structured.Named

/-- A fixed, explicit numbering of symbolic direct registers. The embedding is
compiler metadata, not an instruction that evaluates an arbitrary function. -/
structure Allocation (V : Type) where
  count : ℕ
  index : V ↪ Fin count

namespace Allocation

def fin (count : ℕ) : Allocation (Fin count) := ⟨count, Function.Embedding.refl _⟩

def address {V : Type} (a : Allocation V) (base : ℕ) (v : V) : ℕ :=
  base + (a.index v).val

def limit {V : Type} (a : Allocation V) (base : ℕ) : ℕ := base + a.count

def cells {V : Type} (a : Allocation V) (base : ℕ) : Finset ℕ :=
  Finset.Ico base (a.limit base)

@[simp] theorem fin_address (count base : ℕ) (v : Fin count) :
    (fin count).address base v = base + v.val := rfl

theorem address_bounds {V : Type} (a : Allocation V) (base : ℕ) (v : V) :
    base ≤ a.address base v ∧ a.address base v < a.limit base := by
  simp only [address, limit]
  omega

theorem address_mem {V : Type} (a : Allocation V) (base : ℕ) (v : V) :
    a.address base v ∈ a.cells base := Finset.mem_Ico.mpr (a.address_bounds base v)

end Allocation

inductive Op (V : Type) where
  | const (dst : V) (value : ℤ)
  | add (dst left right : V)
  | sub (dst left right : V)
  | mul (dst left right : V)
  | ediv (dst left right : V)
  | emod (dst left right : V)
  | load (dst pointer : V)
  | store (pointer source : V)
  | fairBit (dst : V)
  deriving DecidableEq

def Op.rename {V W : Type} (f : V → W) : Op V → Op W
  | .const d z => .const (f d) z
  | .add d l r => .add (f d) (f l) (f r)
  | .sub d l r => .sub (f d) (f l) (f r)
  | .mul d l r => .mul (f d) (f l) (f r)
  | .ediv d l r => .ediv (f d) (f l) (f r)
  | .emod d l r => .emod (f d) (f l) (f r)
  | .load d p => .load (f d) (f p)
  | .store p s => .store (f p) (f s)
  | .fairBit d => .fairBit (f d)

def Op.lower {V : Type} (a : Allocation V) (base : ℕ) : Op V → Structured.Op
  | .const d z => .const (a.address base d) z
  | .add d l r => .add (a.address base d) (a.address base l) (a.address base r)
  | .sub d l r => .sub (a.address base d) (a.address base l) (a.address base r)
  | .mul d l r => .mul (a.address base d) (a.address base l) (a.address base r)
  | .ediv d l r => .ediv (a.address base d) (a.address base l) (a.address base r)
  | .emod d l r => .emod (a.address base d) (a.address base l) (a.address base r)
  | .load d p => .load (a.address base d) (a.address base p)
  | .store p s => .store (a.address base p) (a.address base s)
  | .fairBit d => .fairBit (a.address base d)

inductive Stmt (V : Type) where
  | skip
  | atom (op : Op V)
  | seq (first second : Stmt V)
  | ifPos (condition : V) (yes no : Stmt V)
  | whilePos (condition : V) (body : Stmt V)
  deriving DecidableEq

def Stmt.rename {V W : Type} (f : V → W) : Stmt V → Stmt W
  | .skip => .skip
  | .atom op => .atom (op.rename f)
  | .seq x y => .seq (x.rename f) (y.rename f)
  | .ifPos r x y => .ifPos (f r) (x.rename f) (y.rename f)
  | .whilePos r x => .whilePos (f r) (x.rename f)

def Stmt.lower {V : Type} (a : Allocation V) (base : ℕ) : Stmt V → Structured.Stmt
  | .skip => .skip
  | .atom op => .atom (op.lower a base)
  | .seq x y => .seq (x.lower a base) (y.lower a base)
  | .ifPos r x y => .ifPos (a.address base r) (x.lower a base) (y.lower a base)
  | .whilePos r x => .whilePos (a.address base r) (x.lower a base)

end LinftySVP.Algorithm.Structured.Named
