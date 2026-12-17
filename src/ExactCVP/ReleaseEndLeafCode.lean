import ExactCVP.ReleasePickRow
import ExactCVP.ReleaseMatVec
import ExactCVP.ReleaseShearRAM
import ExactCVP.ReleaseAfterDraw

/-! # Fixed leaf programs and the seven paid register writes -/

namespace CVPRelease.EndLeaf

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber CVPBase RationalChart
open PickRow (Prepared Bases)

open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)

/-- The reverse reader returns n in 248 and the complete vector base in 250.
The caller protects the base of T in 218 and the output base in 219.
Even an exhausted ticket has a valid fallback, so acceptance is always one. -/
def adapterOps : Ops :=
  [.const r[215] 1, .mul r[210] r[248] r[215], .mul r[211] r[248] r[215],
   .mul r[212] r[218] r[215], .mul r[213] r[250] r[215], .mul r[214] r[219] r[215],
   .const r[216] 1]

def adapter : Text := block adapterOps
def finish : Text := .seq adapter MatVec.imageText
def text : Text := .seq PickRow.text finish

/-- With zero columns both input ranges are empty. Only n and the
destination pointer are read from the caller by this adapter. -/
def zeroOps : Ops :=
  [.const r[215] 1, .mul r[210] r[248] r[215], .const r[211] 0,
   .mul r[212] r[219] r[215], .mul r[213] r[219] r[215], .mul r[214] r[219] r[215],
   .const r[216] 0]

def emptyText : Text := .seq (block zeroOps) MatVec.imageText
/-- Branch on the actual child length before the first cumulative load. -/
def dispatch : Text := .ifPos r[211] text emptyText

theorem adapter_size : (lowered adapter).size = 7 := rfl
theorem text_size : (lowered text).size = 524 := rfl
theorem empty_size : (lowered emptyText).size = 38 := rfl
theorem dispatch_size : (lowered dispatch).size = 565 := rfl
theorem text_clean : coinFree (lowered text) = true :=
  coinFree_seq PickRow.text_clean (coinFree_seq (a := adapter) rfl (MatVec.kernel_clean false))
theorem empty_clean : coinFree (lowered emptyText) = true := rfl
theorem dispatch_clean : coinFree (lowered dispatch) = true := rfl

def regs := rg 210 7
def tailWrites (dst n : ℕ) := regs ∪ MatVec.writes dst n
def writes (a : Bases) (dst n k : ℕ) := PickRow.joinedWrites a.vec n k ∪ tailWrites dst n

variable {W V : Window} {p q dst n fuel : ℕ} {m u : Memory} {t : Text}
    {P : Program} {s z : State} {E : Finset ℕ}

theorem adapter_exact (b : MatVec.Layout W p q dst n n)
    (dim : m 248 = (n : ℤ)) (vec : m 250 = (q : ℤ))
    (mat : m 218 = (p : ℤ)) (dest : m 219 = (dst : ℤ)) :
    ∃ u, Edge.ExactRun W adapter m u 7 regs ∧ MatVec.Args p q dst n n 1 true u := by
  have room := b.room
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have dn := address_word (w := W) b.rows
  have dp := address_word (w := W) ((Nat.le_add_right ..).trans b.matrixEnd)
  have dq := address_word (w := W) ((Nat.le_add_right ..).trans b.vectorEnd)
  have dr := address_word (w := W) ((Nat.le_add_right ..).trans b.outputEnd)
  simp at dn dp dq dr
  have safe : safeBlock W adapterOps m := by
    simp [adapterOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, dim, vec, mat, dest]
    omega
  have wr : writesIn regs adapterOps m := by
    simp [regs, adapterOps, writesIn, Named.Op.lower, writeAddress, mem_rg]
  refine ⟨_, Edge.ExactRun.ofBlock adapterOps safe wr, ?_⟩
  constructor <;> simp [adapterOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    dim, vec, mat, dest]

theorem zero_exact (high : 256 < dst) (bound : dst+n ≤ W.hi)
    (dim : m 248 = (n : ℤ)) (dest : m 219 = (dst : ℤ)) :
    ∃ u, Edge.ExactRun W (block zeroOps) m u 7 regs ∧ MatVec.Args dst dst dst n 0 1 false u := by
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have dn := address_word (w := W) (show n ≤ W.hi by omega)
  have dr := address_word (w := W) (show dst ≤ W.hi by omega)
  simp at dn dr
  have safe : safeBlock W zeroOps m := by
    simp [zeroOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, dim, dest]
    omega
  have wr : writesIn regs zeroOps m := by
    simp [regs, zeroOps, writesIn, Named.Op.lower, writeAddress, mem_rg]
  refine ⟨_, Edge.ExactRun.ofBlock zeroOps safe wr, ?_⟩
  constructor <;> simp [zeroOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, dim, dest]

/-- Widen placement bounds without changing the chosen state, instructions,
or measured price of the run. -/
theorem widen_span {L : ℕ} (hi : W.hi ≤ V.hi) (wide : W.width ≤ V.width)
    (h : Span W L P s z fuel) : Span V L P s z fuel := by
  have ha : addressBits (max W.hi L) ≤ addressBits (max V.hi L) :=
    Nat.size_le_size (max_le_max_right L hi)
  have rate : W.unit L ≤ V.unit L := by
    rw [MatVec.price_eq, MatVec.price_eq]
    exact Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) _)
  exact ⟨h.run, h.prefix.mono hi (by simp only [Window.env]; omega),
    h.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_right fuel rate) _)⟩

theorem widen_return (hi : W.hi ≤ V.hi) (wide : W.width ≤ V.width)
    (h : PickRow.Return W t s z fuel E) : PickRow.Return V t s z fuel E := by
  refine ⟨h.start, ?_, h.pc, h.live, h.frame, h.written,
    fun host code L fit => widen_span hi wide (h.placed host code L fit)⟩
  intro v hv
  obtain ⟨y, mem, pc, live, span⟩ := h.steps v hv
  exact ⟨y, mem, pc, live, fun host go code L fit => widen_span hi wide (span host go code L fit)⟩

#print axioms adapterOps
#print axioms adapter
#print axioms text
#print axioms emptyText
#print axioms dispatch
#print axioms adapter_exact
#print axioms zero_exact
#print axioms widen_return

end CVPRelease.EndLeaf
