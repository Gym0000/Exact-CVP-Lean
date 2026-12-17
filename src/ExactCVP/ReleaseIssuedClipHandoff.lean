import ExactCVP.ReleaseIssuedClipAdapter

/-! # The handoff on the full support of the issued distribution -/

namespace CVPRelease.IssuedClip

open LinftySVP.Algorithm (Memory Program State bits)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Layered.Main (Text lowered)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff svpBits)
open MatVec (Mat)
open CVPRelease.Flow (Exit)
open Simulation (Mark)
open Issued (dst read)
open NetTape (Call Plan)
open QueryRAM (inputBits)

variable {m n b q r p z o u T : ℕ} {e : ℤ} {X : Mat m n} {A : Basis m n}
  {H S : Program} {s : State} {μ : PMF (Exit Mark)} {y : Exit Mark} {c : Call m n}

def length (c : Call m n) := (svpBits c.query).length

noncomputable def payloadWidth (e : ℤ) (X : Mat m n) (c : Call m n) :=
  width (inputBits e X c.change) (bits c.multiplier) (length c)

/-- The two arithmetic inputs and the individual low-register values,
including the disabled multiplier on the failure path. -/
structure Ready (q d b z o u w : ℕ) (e : ℤ) (X : Mat m n) (c : Call m n)
    (reply : Option (Coeff n)) (t : Memory) : Prop where
  args : MatVec.Args q d o n n c.multiplier reply.isSome t
  input : MatVec.FinishInput q d o w (.ask c) reply t
  original : ClipRAM.Original b z u e X t

theorem input_width (pos : 0 < e) (X : Mat m n) (c : Call m n) :
    Edge.FitsTable (payloadWidth e X c) X ∧ bits e ≤ payloadWidth e X c := by
  have h := QueryRAM.inputBounds pos X c.change
  exact ⟨fun i j => (h.left i j).trans width_input, h.denom.trans width_input⟩

section
variable (h : Issued.Run H S s b q r p e c.multiplier X c.change c.query T μ)
    (hy : y ∈ μ.support)
include h hy

/-- The tested flag is the parser's flag, even for a partially filled table.
The payload theorem supplies the positive case and observation supplies zero. -/
theorem ports :
    Ports q (dst p (length c)) n c.multiplier (read n y.state.mem).isSome y.state.mem := by
  have kept := h.retained hy
  refine ⟨kept.rank,kept.table,kept.factor,kept.matrix,?_⟩
  cases val : read n y.state.mem with
  | some x => exact (h.payload hy val).1
  | none =>
    rw [h.read_eq hy, (h.observed hy).1] at val
    exact (h.observed hy).2.1.mpr val

/-- Only the successful branch uses the parsed vector. Its addresses come
from registers 17 and 13 in the supported state. -/
theorem transferred {t : Memory} (fr : SameOutside copies y.state.mem t)
    (args : MatVec.Args q (dst p (length c)) o n n c.multiplier (read n y.state.mem).isSome t) :
    MatVec.FinishInput q (dst p (length c)) o (payloadWidth e X c)
      (.ask c) (read n y.state.mem) t := by
  cases val : read n y.state.mem with
  | none => rw [val] at args; exact ⟨_,args⟩
  | some x =>
    rw [val] at args
    obtain ⟨_,_,_,_,data,_⟩ := h.payload hy val
    have kept := h.retained hy
    rw [kept.matrix, kept.table, Int.toNat_natCast, Int.toNat_natCast] at data
    have := h.layout.rightHigh
    have := h.layout.high
    have := before_table p (length c)
    refine ⟨args, ⟨fun i j => (copy_high fr _ (by omega)).trans (data.data i j),
      fun i => (copy_high fr _ (by omega)).trans (data.vec i),
      data.matrixBits, data.vectorBits⟩, width_factor⟩

/-- The adapter accepts every issued exit without a post-call ABI premise. -/
theorem handoff (lay : Layout b q r p z o m n) (reserve : Reserved m b z u o e s.mem) :
    let w := payloadWidth e X c
    let W := window p (length c) w m n u
    ∃ t, Edge.ExactRun W adapter y.state.mem t 13 copies ∧
      Ready q (dst p (length c)) b z o u w e X c (read n y.state.mem) t := by
  intro w W
  have room : w ≤ W.width := by
    have hw : 3*w ≤ W.width := (ClipRAM.finish_width ..).1
    omega
  obtain ⟨t,path,args,orig⟩ := copy_exact (lay.finish (w := w) (u := u) (run_cap h))
    (ports h hy) (reserve.survives h hy) (h.retained hy).left
    (width_factor.trans room) ((input_width h.positive X c).2.trans room) width_exponent
  exact ⟨t,path,args,transferred h hy path.frame args,orig⟩

theorem adapter_runs (lay : Layout b q r p z o m n) (reserve : Reserved m b z u o e s.mem) :
    let w := payloadWidth e X c
    Runs (window p (length c) w m n u) adapter y.state.mem 13 copies
      (Ready q (dst p (length c)) b z o u w e X c (read n y.state.mem)) := by
  obtain ⟨_,path,out⟩ := handoff h hy lay reserve
  exact path.runs out

end

def text : Text := .seq adapter ClipRAM.finishText
def writes (z o m n : ℕ) := copies ∪ ClipRAM.finishWrites z o m n
def budget (w m n u : ℕ) := 13 + ClipRAM.finishBudget w m n u

theorem deterministic : RSA.Machine.Primitives.coinFree (lowered text) = true :=
  coinFree_seq copy_clean ClipRAM.finish_clean

theorem size : (lowered text).size = 192 := rfl

/-- Structured execution of the entire deterministic continuation. The
witness includes the prefix at the number of steps actually taken. -/
theorem runs (h : Issued.Run H S s b q r p e c.multiplier X c.change c.query T μ)
    (hy : y ∈ μ.support) (lay : Layout b q r p z o m n)
    (reserve : Reserved m b z u o e s.mem) (rep : QueryRAM.Represents X e A) :
    let w := payloadWidth e X c
    let raw := (Plan.ask c).finish (read n y.state.mem)
    Runs (window p (length c) w m n u) text y.state.mem (budget w m n u) (writes z o m n)
      (ClipRAM.Finished q (dst p (length c)) b z o u w e A X raw) := by
  intro w raw
  apply (adapter_runs h hy lay reserve).seq
  intro t _ ready
  obtain ⟨hx,he⟩ := input_width h.positive X c
  obtain ⟨hw,wide⟩ := ClipRAM.finish_width (Issued.frontier p (length c)) w m n u
  exact (ClipRAM.finish_run (lay.finish (run_cap h)) ready.input ready.original
    ⟨h.positive,rep⟩ hx he hw wide).result (fun _ _ result => result.1)

end CVPRelease.IssuedClip
