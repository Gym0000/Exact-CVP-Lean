import ExactCVP.ReleaseTransportBounds

/-!
# The common return fragment for both rank regimes

The only indirect accesses are those of the unscaled matrix image. Register
215 is deliberately left alone. The public scratch base is a computed word
in 204, never an indirect address in this fragment.
-/

namespace CVPRelease.Transport

open LinftySVP.Algorithm (Memory Program)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives (coinFree)
open Spec (Coeff)

/-- Install both dimensions, three bases, and the unconditional image flag.
The one used for copying is itself initialized by the first instruction. -/
def setupOps : Ops :=
  [.const ⟨216, by decide⟩ 1,
   .mul ⟨210, by decide⟩ ⟨240, by decide⟩ ⟨216, by decide⟩,
   .mul ⟨211, by decide⟩ ⟨240, by decide⟩ ⟨216, by decide⟩,
   .mul ⟨212, by decide⟩ ⟨245, by decide⟩ ⟨216, by decide⟩,
   .mul ⟨213, by decide⟩ ⟨202, by decide⟩ ⟨216, by decide⟩,
   .mul ⟨214, by decide⟩ ⟨204, by decide⟩ ⟨216, by decide⟩]

/-- Save the vector base before adding the rank to it. Recover the original
length from 242, never from a solver query or a candidate descriptor. -/
def prepareOps : Ops :=
  [.const ⟨200, by decide⟩ 1,
   .mul ⟨202, by decide⟩ ⟨204, by decide⟩ ⟨200, by decide⟩,
   .mul ⟨203, by decide⟩ ⟨240, by decide⟩ ⟨200, by decide⟩,
   .add ⟨204, by decide⟩ ⟨204, by decide⟩ ⟨240, by decide⟩,
   .const ⟨20, by decide⟩ 256,
   .add ⟨20, by decide⟩ ⟨242, by decide⟩ ⟨20, by decide⟩]

def square : Named.Op (Fin 256) :=
  .mul ⟨20, by decide⟩ ⟨20, by decide⟩ ⟨20, by decide⟩

def finishOps : Ops := [.add ⟨204, by decide⟩ ⟨204, by decide⟩ ⟨20, by decide⟩]

def suffixText : Text :=
  .seq (block prepareOps) (.seq (block (List.replicate 10 square)) (block finishOps))

/-- No branch selector, exponent, pointer or dimension specializes this text. -/
def text : Text := .seq (block setupOps) (.seq MatVec.imageText suffixText)

def program (pc : ℕ) : Program := fragment ctl (lowered text) pc

theorem clean : coinFree (lowered text) = true := rfl
theorem text_size : (lowered text).size = 54 := rfl

theorem program_length (pc : ℕ) : (program pc).length = 54 := by
  rw [program, LinftySVP.Algorithm.Structured.fragment_length, text_size]

theorem placement (before after : Program) :
    At (before ++ program before.length ++ after) before.length (program before.length) := by
  intro i hi
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

def ticks (n : ℕ) := 6 + (MatVec.ticks n n + 17)

theorem ticks_eq (n : ℕ) : ticks n = 31 + n * (10*n + 15) := by
  rw [ticks, (MatVec.rate n n).1]
  omega

def setupWrites : Finset ℕ := {210,211,212,213,214,216}
def suffixWrites : Finset ℕ := {20,200,202,203,204}

def writes (dst n : ℕ) : Finset ℕ := setupWrites ∪ (MatVec.writes dst n ∪ suffixWrites)

theorem mem_writes {i dst n : ℕ} : i ∈ writes dst n ↔
    (20 ≤ i ∧ i < 30) ∨ i = 200 ∨ (202 ≤ i ∧ i ≤ 204) ∨
    (210 ≤ i ∧ i ≤ 214) ∨ i = 216 ∨ i = 256 ∨ (dst ≤ i ∧ i < dst+n) := by
  simp only [writes, setupWrites, suffixWrites, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, MatVec.mem_writes]
  omega

/-- The cost window ends at the exclusive end of the *vector*. -/
def window (L w dst n : ℕ) : Window := ⟨258, dst+n, 3*w + powerBits L, by decide⟩

variable {n L w base src dst : ℕ} {U : Tiny.Change n} {z : Coeff n} {m : Memory}

/-- Both branches supply the same five live words. Source arrays may overlap.
No other words, including the entire destination, are required to be clean. -/
structure Entry (L w base src dst : ℕ) (U : Tiny.Change n) (z : Coeff n) (m : Memory) : Prop where
  rank : m 240 = (n : ℤ)
  wire : m 242 = (L : ℤ)
  matrix : m 245 = (base : ℤ)
  vector : m 202 = (src : ℤ)
  dest : m 204 = (dst : ℤ)
  rank_le : n ≤ L
  matrixHigh : 258 ≤ base
  vectorHigh : 258 ≤ src
  matrixEnd : base + n*n ≤ dst
  vectorEnd : src + n ≤ dst
  payload : MatVec.Inputs base src w U z m

theorem Entry.high (h : Entry L w base src dst U z m) : 258 ≤ dst :=
  h.vectorHigh.trans ((Nat.le_add_right ..).trans h.vectorEnd)

theorem Entry.layout (h : Entry L w base src dst U z m) :
    MatVec.Layout (window L w dst n) base src dst n n := by
  have a := h.matrixEnd
  have b := h.vectorEnd
  have c := h.matrixHigh
  have d := h.vectorHigh
  refine ⟨by omega, by omega, by omega, a.trans (Nat.le_add_right ..),
    b.trans (Nat.le_add_right ..), le_rfl, ?_, ?_⟩ <;>
    apply Finset.disjoint_left.mpr <;> intro i hi hj <;> rw [mem_rg] at hi hj <;> omega

/-- The actual public descriptors together with the resident signed image. -/
structure Output (L dst : ℕ) (y : Coeff n) (m : Memory) : Prop where
  flag : m 200 = 1
  vector : m 202 = (dst : ℤ)
  rank : m 203 = (n : ℤ)
  scratch : m 204 = (pointer L dst n : ℤ)
  image : Edge.RowAt m dst y

#print axioms setupOps
#print axioms prepareOps
#print axioms square
#print axioms finishOps
#print axioms suffixText
#print axioms text
#print axioms program
#print axioms ticks
#print axioms ticks_eq
#print axioms window
#print axioms mem_writes
#print axioms Entry.layout

end CVPRelease.Transport
