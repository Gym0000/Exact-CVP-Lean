import ExactCVP.ReleaseClipRAMCost

/-!
# Physical handoff from MatVec

The decoder uses 210–214 for n, n, D, reply and destination. The caller
also supplies m, X and the zero workspace in 230–232. Save both old
source addresses, install the original rectangular instance, then
restore the three borrowed descriptor cells on return.
-/

namespace CVPRelease.ClipRAM

open LinftySVP.Algorithm (bits addressBits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun)

open Chunks (blockLog indirect)
open Edge (Observed Log loopLog)
open ScoreRAM (Traced)

variable {W : Window} {s y : Memory} {p q r m n u w : ℕ} {e : ℤ}
  {A : Spec.Basis m n} {X : IntTable m n} {z : Spec.Coeff n}
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.Structured (At fragment SameOutside)

variable {P : Program} {x b : State} {H L : ℕ}
open NetTape (Plan)
variable {d v : ℕ} {plan : Plan m n} {reply : Option (Spec.Coeff n)}

def switchOps : Ops :=
  [.const ⟨20, by decide⟩ 1,
   .mul ⟨226, by decide⟩ ⟨212, by decide⟩ ⟨20, by decide⟩,
   .mul ⟨227, by decide⟩ ⟨213, by decide⟩ ⟨20, by decide⟩,
   .mul ⟨210, by decide⟩ ⟨230, by decide⟩ ⟨20, by decide⟩,
   .mul ⟨212, by decide⟩ ⟨231, by decide⟩ ⟨20, by decide⟩,
   .mul ⟨213, by decide⟩ ⟨232, by decide⟩ ⟨20, by decide⟩]

def restoreOps : Ops :=
  [.const ⟨20, by decide⟩ 1,
   .mul ⟨210, by decide⟩ ⟨211, by decide⟩ ⟨20, by decide⟩,
   .mul ⟨212, by decide⟩ ⟨226, by decide⟩ ⟨20, by decide⟩,
   .mul ⟨213, by decide⟩ ⟨227, by decide⟩ ⟨20, by decide⟩]

def afterText : Text := .seq (block switchOps) (.seq clipText (block restoreOps))
def finishText : Text := .seq MatVec.decodeText afterText
def finishProgram (pc : ℕ) : Program := fragment ctl (lowered finishText) pc

theorem finish_clean : RSA.Machine.Primitives.coinFree (lowered finishText) = true := rfl
theorem finish_size : (lowered finishText).size = 179 := rfl

def switchWrites : Finset ℕ := {20,210,212,213,226,227}
def afterWrites (q r m n : ℕ) := switchWrites ∪ writes q r m n
def finishWrites (q r m n : ℕ) := MatVec.writes r n ∪ afterWrites q r m n

def finishBudget (w m n u : ℕ) := MatVec.decodeTicks n w + (6 + (budget m n u + 4))

theorem finish_rate (w m n u : ℕ) :
    finishBudget w m n u =
      10*n*n + 66*n + 35 + 24*w + 12*n.size + 10 + budget m n u := by
  rw [finishBudget, MatVec.decode_rate]
  omega

structure FinishLayout (W : Window) (d v p q r m n : ℕ) : Prop where
  decoder : MatVec.Layout W d v r n n
  clip : Layout W p q r m n
  change : Disjoint (rg d (n*n)) (rg q m)
  reply : Disjoint (rg v n) (rg q m)

structure Original (p q u : ℕ) (e : ℤ) (X : IntTable m n) (s : Memory) : Prop where
  rows : s 230 = (m : ℤ)
  matrix : s 231 = (p : ℤ)
  target : s 232 = (q : ℤ)
  scale : s 217 = e
  exponent : s 218 = (u : ℤ)
  xs : TableAt s p X

/-- Only the descriptor information common to all decoder paths. -/
structure Sources (d v r n : ℕ) (s : Memory) : Prop where
  rows : s 210 = (n : ℤ)
  cols : s 211 = (n : ℤ)
  change : s 212 = (d : ℤ)
  reply : s 213 = (v : ℤ)
  dest : s 214 = (r : ℤ)

theorem sources_of_finish (h : MatVec.FinishInput d v r w plan reply s) : Sources d v r n s := by
  have take {a : ℤ} {ok : Bool} (args : MatVec.Args d v r n n a ok s) : Sources d v r n s :=
    ⟨args.rows, args.cols, args.matrix, args.vector, args.dest⟩
  cases plan with
  | padding | rejected => obtain ⟨_, a⟩ := h; exact take a
  | ask c =>
    cases reply with
    | none => obtain ⟨_, a⟩ := h; exact take a
    | some x => exact take h.1

theorem decoder_keep (lay : FinishLayout W d v p q r m n)
    (src : Sources d v r n s) (h : Original p q u e X s)
    (fr : SameOutside (MatVec.writes r n) s y) :
    Sources d v r n y ∧ Original p q u e X y := by
  have eq := (lay.decoder.preserved fr).1
  refine ⟨⟨(eq 210 (by decide) (by decide)).trans src.rows,
    (eq 211 (by decide) (by decide)).trans src.cols,
    (eq 212 (by decide) (by decide)).trans src.change,
    (eq 213 (by decide) (by decide)).trans src.reply,
    (eq 214 (by decide) (by decide)).trans src.dest⟩,
    (eq 230 (by decide) (by decide)).trans h.rows, (eq 231 (by decide) (by decide)).trans h.matrix,
    (eq 232 (by decide) (by decide)).trans h.target, (eq 217 (by decide) (by decide)).trans h.scale,
    (eq 218 (by decide) (by decide)).trans h.exponent, ?_⟩
  intro i j
  have := lay.clip.xHigh
  have no := Finset.disjoint_left.mp lay.clip.xr (Edge.row_mem p i j)
  rw [mem_rg] at no
  exact (fr _ (by rw [MatVec.mem_writes]; omega)).trans (h.xs i j)

theorem switch_exact (lay : FinishLayout W d v p q r m n)
    (src : Sources d v r n s) (h : Original p q u e X s) (row : RowAt s r z) :
    ∃ a, ExactRun W (block switchOps) s a 6 switchWrites ∧
      Input p q r u e X z a ∧ a 226 = (d : ℤ) ∧ a 227 = (v : ℤ) := by
  have room := lay.decoder.room
  have wd : addressBits d ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans lay.decoder.matrixEnd)
  have wv : addressBits v ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans lay.decoder.vectorEnd)
  have wm : addressBits m ≤ (W.env 0).width :=
    address_word ((Nat.le_add_left ..).trans lay.clip.vEnd)
  have wp : addressBits p ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans lay.clip.xEnd)
  have wq : addressBits q ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans lay.clip.vEnd)
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W switchOps s := by
    simp [switchOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, h.rows, h.matrix, h.target, src.change, src.reply,
      wd, wv, wm, wp, wq, one]
    omega
  have wr : writesIn switchWrites switchOps s := by
    simp [switchOps, writesIn, Named.Op.lower, writeAddress, switchWrites]
  have path := ExactRun.ofBlock _ safe wr
  have := lay.clip.xHigh
  have := lay.clip.zHigh
  have high (a : ℕ) (ha : 258 ≤ a) : evalBlock switchOps s a = s a :=
    path.frame _ (by simp only [switchWrites, Finset.mem_insert, Finset.mem_singleton]; omega)
  refine ⟨_, path, ⟨⟨⟨?_, (path.frame _ (by decide)).trans src.cols, ?_, ?_,
    (path.frame _ (by decide)).trans src.dest⟩, (path.frame _ (by decide)).trans h.scale,
    (path.frame _ (by decide)).trans h.exponent⟩, fun i j => (high _ (by omega)).trans (h.xs i j),
    fun i => (high _ (by omega)).trans (row i)⟩, ?_, ?_⟩
  all_goals simp [switchOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    h.rows, h.matrix, h.target, src.change, src.reply]

#print axioms afterText
#print axioms finishText
#print axioms finishProgram
#print axioms switch_exact
#print axioms decoder_keep
#print axioms finish_clean
#print axioms finish_size
#print axioms finish_rate
#print axioms sources_of_finish

end CVPRelease.ClipRAM
