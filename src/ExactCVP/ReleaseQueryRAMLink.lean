import ExactCVP.ReleaseQueryRAMVariants

/-! # Paid linkage to the physical list encoder -/

namespace CVPRelease.QueryRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun FitsTable TableAt)
open MatVec (Mat Vec)
open Spec (Basis)
open scoped Matrix
open LinftySVP.Algorithm.Structured.Named.Op (lower)

variable {W : Window} {s u : Memory} {m n p q r w k : ℕ} {e : ℤ}
  {X : Mat m n} {D : Mat n n} {A : Basis m n}

variable {d : ℕ}

/-- The caller supplies only the wire destination at 204 in addition to
the query ABI. Both the source pointer and field count are computed. -/
def linkOps : Ops :=
  [.const ⟨202, by decide⟩ 1, .mul ⟨203, by decide⟩ ⟨230, by decide⟩ ⟨231, by decide⟩,
   .add ⟨203, by decide⟩ ⟨203, by decide⟩ ⟨202, by decide⟩,
   .add ⟨203, by decide⟩ ⟨203, by decide⟩ ⟨203, by decide⟩,
   .mul ⟨202, by decide⟩ ⟨234, by decide⟩ ⟨202, by decide⟩]

def wireText : Text := .seq queryText (.seq (block linkOps) OutStream.stream)
def wireCode (pc : ℕ) := fragment ctl (lowered wireText) pc

def capacity (m n w : ℕ) := OutStream.capacity false (count m n) (width m n w)

def wireTicks (m n w : ℕ) :=
  ticks m n w + (5 + OutStream.ticks false (count m n) (width m n w))

def wireWrites (r d m n len : ℕ) :=
  writes r m n ∪ ({202,203} ∪ OutStream.writes d (1+len))

theorem wire_clean : RSA.Machine.Primitives.coinFree (lowered wireText) = true := rfl
theorem wire_size : (lowered wireText).size = 125 := rfl

theorem link_exact (lay : Layout W p q r m n) (args : Args p q r m n e s)
    (hw : width m n w ≤ W.width) :
    ∃ u, ExactRun W (block linkOps) s u 5 {202,203} ∧ u 202 = (r : ℤ) ∧
      u 203 = (count m n : ℤ) := by
  have room := lay.room
  have total := lay.total
  have hi := lay.destEnd
  unfold count at hi
  have wm : addressBits m ≤ (W.env 0).width := by
    apply le_trans _ (wide hw)
    change m.size ≤ _
    unfold width
    omega
  have wn : addressBits n ≤ (W.env 0).width := address_word lay.cols
  have wr : addressBits r ≤ (W.env 0).width := address_word (i := r) (by omega)
  have unit : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have mul : bits ((m : ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word total
  have inc : bits ((m : ℤ)*n+1) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Int.natCast_succ]
    exact address_word (by omega)
  have safe : safeBlock W linkOps s := by
    simp [linkOps, safeBlock, safeOp, lower, instruction, eval, operands, memoryAddresses,
      Finsupp.update_apply, args.rows, args.cols, args.dest, wr, wm, wn, mul, inc]
    omega
  have dest : writesIn {202,203} linkOps s := by
    simp [linkOps, writesIn, lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock linkOps safe dest, ?_, ?_⟩ <;>
    simp [linkOps, evalBlock, lower, eval, Finsupp.update_apply, args.rows, args.cols,
      args.dest, count]
  ring

theorem link_input (lay : Layout W p q r m n) (args : Args p q r m n e s)
    (hw : width m n w ≤ W.width) (out : Output r w A s) (dest : s 204 = (d : ℤ)) :
    Runs W (block linkOps) s 5 {202,203}
      (fun u => OutStream.Input u r d (Spec.basisFields A)) := by
  obtain ⟨u,path,base,num⟩ := link_exact lay args hw
  have hr := lay.destHigh
  refine path.runs ⟨base,?_,(path.frame 204 (by decide)).trans dest,fun i => ?_⟩
  · rw [Wire.basisFields_length]
    exact num
  · exact (path.frame _ (by simp; omega)).trans (out.fields i)

#print axioms wireText
#print axioms wireCode
#print axioms link_input

end CVPRelease.QueryRAM
