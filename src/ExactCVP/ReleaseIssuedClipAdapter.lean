import ExactCVP.ReleaseIssuedClipLayout

/-! # A fixed register adapter from the parser to the two arithmetic kernels -/

namespace CVPRelease.IssuedClip

open LinftySVP.Algorithm (Memory Program bits addressBits)
open LinftySVP.Algorithm.Structured (SameOutside fragment fragment_length fragment_seq)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun)
open MatVec (Mat)

/-- One shared constant, two copies of the rank, and one copy each of the
matrix, reply, output, signed factor, status and five original descriptors. -/
def copyOps : Ops :=
  [.const ⟨20, by decide⟩ 1,
   .mul ⟨210, by decide⟩ ⟨12, by decide⟩ ⟨20, by decide⟩,
   .mul ⟨211, by decide⟩ ⟨12, by decide⟩ ⟨20, by decide⟩,
   .mul ⟨212, by decide⟩ ⟨17, by decide⟩ ⟨20, by decide⟩,
   .mul ⟨213, by decide⟩ ⟨13, by decide⟩ ⟨20, by decide⟩,
   .mul ⟨214, by decide⟩ ⟨245, by decide⟩ ⟨20, by decide⟩,
   .mul ⟨215, by decide⟩ ⟨16, by decide⟩ ⟨20, by decide⟩,
   .mul ⟨216, by decide⟩ ⟨2, by decide⟩ ⟨20, by decide⟩,
   .mul ⟨230, by decide⟩ ⟨240, by decide⟩ ⟨20, by decide⟩,
   .mul ⟨231, by decide⟩ ⟨241, by decide⟩ ⟨20, by decide⟩,
   .mul ⟨232, by decide⟩ ⟨242, by decide⟩ ⟨20, by decide⟩,
   .mul ⟨217, by decide⟩ ⟨243, by decide⟩ ⟨20, by decide⟩,
   .mul ⟨218, by decide⟩ ⟨244, by decide⟩ ⟨20, by decide⟩]

def adapter : Text := block copyOps
def copyProgram (pc : ℕ) : Program := fragment ctl (lowered adapter) pc
def copies : Finset ℕ := {20,210,211,212,213,214,215,216,217,218,230,231,232}

theorem copy_size : (lowered adapter).size = 13 := rfl
theorem copy_clean : RSA.Machine.Primitives.coinFree (lowered adapter) = true := rfl

theorem copy_image (pc : ℕ) : copyProgram pc =
    [.const 20 1, .mul 210 12 20, .mul 211 12 20, .mul 212 17 20, .mul 213 13 20,
     .mul 214 245 20, .mul 215 16 20, .mul 216 2 20, .mul 230 240 20,
     .mul 231 241 20, .mul 232 242 20, .mul 217 243 20, .mul 218 244 20] := rfl

theorem mem_copies {i : ℕ} : i ∈ copies ↔ i = 20 ∨ (210 ≤ i ∧ i ≤ 218) ∨
    (230 ≤ i ∧ i ≤ 232) := by
  simp only [copies, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- The logical input of the copy block, proved below from a supported exit. -/
structure Ports (q d n : ℕ) (a : ℤ) (ok : Bool) (t : Memory) : Prop where
  rank : t 12 = (n : ℤ)
  table : t 13 = (d : ℤ)
  factor : t 16 = a
  matrix : t 17 = (q : ℤ)
  flag : t 2 = if ok then 1 else 0

variable {W : Window} {s t : Memory} {m n b q d z o u w : ℕ} {a e : ℤ}
  {ok : Bool} {X : Mat m n}

theorem copy_high (fr : SameOutside copies s t) (i : ℕ) (hi : 232 < i) : t i = s i :=
  fr _ (by rw [mem_copies]; omega)

theorem copy_safe (lay : ClipRAM.FinishLayout W q d b z o m n)
    (ports : Ports q d n a ok s) (h : Reserved m b z u o e s)
    (wa : bits a ≤ W.width) (we : bits e ≤ W.width) (wu : bits (u : ℤ) ≤ W.width) :
    safeBlock W copyOps s := by
  have room := lay.decoder.room
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wn : addressBits n ≤ (W.env 0).width := address_word lay.decoder.cols
  have wm : addressBits m ≤ (W.env 0).width :=
    address_word ((Nat.le_add_left ..).trans lay.clip.vEnd)
  have wq : addressBits q ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans lay.decoder.matrixEnd)
  have wd : addressBits d ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans lay.decoder.vectorEnd)
  have wo : addressBits o ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans lay.decoder.outputEnd)
  have wb : addressBits b ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans lay.clip.xEnd)
  have wz : addressBits z ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans lay.clip.vEnd)
  have flag : bits (s 2) ≤ (W.env 0).width := by
    rw [ports.flag]
    split
    · exact one
    · exact Nat.zero_le _
  have fa := data_word (w := W) wa
  have fe := data_word (w := W) we
  have fu : addressBits u ≤ (W.env 0).width := data_word (w := W) wu
  simp [copyOps, safeBlock, safeOp, lower, instruction, eval, operands, memoryAddresses,
    Finsupp.update_apply, ports.rank, ports.table, ports.factor, ports.matrix, h.output,
    h.rows, h.matrix, h.target, h.scale, h.exponent, wn, wm, wq, wd, wo, wb, wz, flag, fa, fe, fu, one]
  omega

/-- Exact count, location-independent prefix and frame. No descriptor at
210–218 or 230–232, including the old flag, is an input of this theorem. -/
theorem copy_exact (lay : ClipRAM.FinishLayout W q d b z o m n)
    (ports : Ports q d n a ok s) (h : Reserved m b z u o e s)
    (xs : Edge.TableAt s b X)
    (wa : bits a ≤ W.width) (we : bits e ≤ W.width) (wu : bits (u : ℤ) ≤ W.width) :
    ∃ t, ExactRun W adapter s t 13 copies ∧ MatVec.Args q d o n n a ok t ∧
      ClipRAM.Original b z u e X t := by
  have wr : writesIn copies copyOps s := by
    simp [copyOps, copies, writesIn, lower, writeAddress]
  have path := ExactRun.ofBlock _ (copy_safe lay ports h wa we wu) wr
  have := lay.clip.xHigh
  refine ⟨_, path, ⟨?_,?_,?_,?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_,?_,
    fun i j => (copy_high path.frame _ (by omega)).trans (xs i j)⟩⟩
  all_goals simp [copyOps, evalBlock, lower, eval, Finsupp.update_apply, ports.rank,
    ports.table, ports.factor, ports.matrix, ports.flag, h.output, h.rows, h.matrix,
    h.target, h.scale, h.exponent]

theorem copy_runs (lay : ClipRAM.FinishLayout W q d b z o m n)
    (ports : Ports q d n a ok s) (h : Reserved m b z u o e s)
    (xs : Edge.TableAt s b X)
    (wa : bits a ≤ W.width) (we : bits e ≤ W.width) (wu : bits (u : ℤ) ≤ W.width) :
    Runs W adapter s 13 copies (fun t =>
      MatVec.Args q d o n n a ok t ∧ ClipRAM.Original b z u e X t) := by
  obtain ⟨_,path,args,orig⟩ := copy_exact lay ports h xs wa we wu
  exact path.runs ⟨args,orig⟩

end CVPRelease.IssuedClip
