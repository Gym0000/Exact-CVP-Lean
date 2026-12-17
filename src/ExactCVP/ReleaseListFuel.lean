import ExactCVP.ReleaseListReturn
import ExactCVP.ReleaseCorrFuel

/-!
# The list postprocessor with no supplied correction cap

Only the canonical basis fields and two raw positive scale words
are needed to calculate the exact cap. The common score multiplier
belongs to the entire target instance and is kept separately.
-/
namespace CVPRelease.ListFuel
open LinftySVP.Algorithm (State Memory Program bits run)
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open ScheduleRAM (budget Checked Return window)
open FlagImage (Local)
open Spec (Basis Coeff)
open ScoreRAM (clearedX clearedV)
open CorrSpace (Plan)
open CVPBase.Distance (denominator)
open DenomRAM (addrLen)
open scoped RSA.Machine.Primitives

def ops : Ops :=
  [.const r[20] 0,.add r[130] r[136] r[20],.add r[132] r[137] r[20],
    .add r[133] r[138] r[20],.add r[134] r[139] r[20]]
def writes : Finset ℕ := {20,130,132,133,134}
def program (pc : ℕ) :=
  CorrFuel.code pc ++ (ScheduleRAM.code (block ops) (pc+102) ++ ListReturn.program (pc+107))

theorem length (pc : ℕ) : (program pc).length = 790 := by
  simp only [program,List.length_append,CorrFuel.code_length,ListReturn.length,
    ScheduleRAM.block_length,show ops.length = 5 from rfl]

variable {m n p a d x y : ℕ} {H : Program} {A : Basis m n} {t : Fin m → ℚ}
    {us raw : List (Coeff n)} {b q e : ℤ} {s z : State} {plan : Plan}

structure Extras (a : ℕ) (e b q : ℤ) (v : Memory) : Prop where
  cap : v 136 = (a:ℤ)
  multiplier : v 137 = e
  numerator : v 138 = b
  denominator : v 139 = q

def width (a : ℕ) (e b q : ℤ) := a.size + bits e + bits b + bits q

theorem install (h : Extras a e b q s.mem) (live : s.halted = false)
    (code : Guest.Placed H s.pc (ScheduleRAM.code (block ops) s.pc)) :
    ∃ z, Return H ops (width a e b q) 5 writes s z ∧
      z.mem 130 = (a:ℤ) ∧ z.mem 132 = e ∧ z.mem 133 = b ∧ z.mem 134 = q := by
  let W := width a e b q
  have e₁ : bits e ≤ ((window W).env 0).width := by rw [ScheduleRAM.operand_width];unfold W width;omega
  have e₂ : bits b ≤ ((window W).env 0).width := by rw [ScheduleRAM.operand_width];unfold W width;omega
  have e₃ : bits q ≤ ((window W).env 0).width := by rw [ScheduleRAM.operand_width];unfold W width;omega
  have safe : safeBlock (window W) ops s.mem := by
    simp [ops,safeBlock,safeOp,LinftySVP.Algorithm.Structured.Named.Op.lower,instruction,
      eval,operands,memoryAddresses,Finsupp.update_apply,h.cap,h.multiplier,h.numerator,h.denominator,
      e₁,e₂,e₃,ScheduleRAM.wide (B:=W) (x:=a) (by unfold W width;omega)]
    simp [window]
  have stores : writesIn writes ops s.mem := by
    simp [ops,writes,writesIn,LinftySVP.Algorithm.Structured.Named.Op.lower,writeAddress]
  have ok : Checked W ops s.mem (evalBlock ops s.mem) writes := ⟨safe,stores,rfl⟩
  obtain ⟨z,r,eq⟩ := ok.placed (n:=5) rfl rfl (by decide) rfl live code
  refine ⟨z,r,?_,?_,?_,?_⟩ <;>
    simp [eq,ops,evalBlock,LinftySVP.Algorithm.Structured.Named.Op.lower,eval,
      Finsupp.update_apply,h.cap,h.multiplier,h.numerator,h.denominator]

structure Start (plan : Plan) (A : Basis m n) (t : Fin m → ℚ) (us raw : List (Coeff n))
    (p a d x y : ℕ) (b q : ℤ) (s : State) : Prop where
  grid : CorrFuel.Args m n p d x y s.mem
  high : 258 ≤ p
  fields : WordsAt s.mem p (Spec.basisFields A)
  valid : 0 < x ∧ 0 < y
  extras : Extras a (denominator A t) b q s.mem
  positive : 0 < q
  pointers : s.mem 122 = (plan.matrix:ℤ) ∧ s.mem 123 = (plan.target:ℤ) ∧
    s.mem 124 = (plan.moves:ℤ) ∧ s.mem 125 = (us.length:ℤ) ∧
    s.mem 127 = (plan.roots:ℤ) ∧ s.mem 128 = (raw.length:ℤ) ∧ s.mem 129 = (plan.free:ℤ)
  bounds : CorrSpace.Bounds plan m n us.length raw.length
  matrixHigh : 258 ≤ plan.matrix
  targetHigh : 258 ≤ plan.target
  matrix : Edge.TableAt s.mem plan.matrix (clearedX A t)
  target : Edge.RowAt s.mem plan.target (clearedV A t)
  moves : CorrBatch.Rows s.mem plan.moves us
  rows : CorrBatch.Rows s.mem plan.roots raw
  tail : Guest.Clean plan.free s.mem
  live : s.halted = false

/-- The incoming plan's cap field is never read. Register 126 may be dirty. -/
def actual (p : Plan) (A : Basis m n) (d x y : ℕ) : Plan :=
  {p with cap := CleanList.cap A d ((x:ℚ)/y)}

def cost (A : Basis m n) (t : Fin m → ℚ) (p a d x y : ℕ) (b q : ℤ) (pc : ℕ) :=
  CorrFuel.timeBudget m n (CorrFuel.inputLength A) d.size (x.size+y.size) (addrLen p) (addrLen pc) +
    (budget 5 (width a (denominator A t) b q)).time

theorem prefix_run (h : Start plan A t us raw p a d x y b q s)
    (site : Guest.Placed H s.pc (program s.pc)) :
    ∃ v, Local H s v (cost A t p a d x y b q s.pc) ∧ v.pc = s.pc+107 ∧
      ListReturn.Start (actual plan A d x y) A t us raw a d ((x:ℚ)/y) b q v ∧
      Guest.Placed H v.pc (ListReturn.program v.pc) ∧ FlagBank.Before plan.free s.mem v.mem := by
  unfold program at site
  obtain ⟨z,k,r⟩ := CorrFuel.placed_run h.high h.grid h.fields h.valid.2 rfl h.live
    (Compile.placed_left site)
  have top := Compile.placed_right site
  rw [CorrFuel.code_length,← r.pc] at top
  have pre := r.paid.frame
  have keep (i : ℕ) (lo : 136 ≤ i) (hi : i ≤ 139) : z.mem i = s.mem i :=
    pre i (by rw [CorrFuel.mem_writes];omega)
  have ext : Extras a (denominator A t) b q z.mem :=
    ⟨(keep _ le_rfl (by decide)).trans h.extras.cap,
     (keep _ (by decide) (by decide)).trans h.extras.multiplier,
     (keep _ (by decide) (by decide)).trans h.extras.numerator,
     (keep _ (by decide) le_rfl).trans h.extras.denominator⟩
  obtain ⟨v,ret,ha,he,hb,hq⟩ := install ext r.paid.live (Compile.placed_left top)
  have first : run H k s = PMF.pure z := (r.paid.spans _ le_rfl).run
  have reach : z ∈ (run H k s).support := by rw [first];simp
  have one : Local H s z (CorrFuel.timeBudget m n (CorrFuel.inputLength A) d.size
      (x.size+y.size) (addrLen p) (addrLen s.pc)) :=
    ⟨⟨k,Nat.le_of_add_le_add_left ((PublicCopy.live_ticks reach r.paid.live).trans r.time),first⟩,
      r.time,r.paid.live⟩
  have two : Local H z v (budget 5 (width a (denominator A t) b q)).time :=
    ⟨⟨_,Nat.le_mul_of_pos_left _ (by omega),ret.run_eq⟩,ret.paid,ret.live⟩
  have pc : v.pc = s.pc+107 := by rw [ret.next,r.pc]
  have last := Compile.placed_right top
  rw [show (ScheduleRAM.code (block ops) z.pc).length = 5 from rfl,← ret.next,← pc] at last
  have stable (i : ℕ) (ok : 120 ≤ i ∧ i ≤ 129 ∧ i ≠ 126 ∨ i = 131 ∨ 257 ≤ i) :
      v.mem i = s.mem i :=
    (ret.frame i (by simp [writes];omega)).trans (pre i (by rw [CorrFuel.mem_writes];omega))
  have hi (i : ℕ) (low : 257 ≤ i) := stable i (by omega)
  obtain ⟨mx,ty,ms,num,root,count,free⟩ := h.pointers
  have r₀ := h.bounds.matrix
  have r₁ := h.bounds.target
  have r₂ := h.bounds.moves
  have r₃ := h.bounds.roots
  have r₄ := h.bounds.high
  refine ⟨v,one.join two,pc,⟨⟨⟨(stable 120 (by decide)).trans h.grid.rows,
    (stable 121 (by decide)).trans h.grid.cols,(stable 122 (by decide)).trans mx,
    (stable 123 (by decide)).trans ty,(stable 124 (by decide)).trans ms,
    (stable 125 (by decide)).trans num,(ret.frame 126 (by decide)).trans r.result.cap,
    (stable 127 (by decide)).trans root,(stable 128 (by decide)).trans count,
    (stable 129 (by decide)).trans free⟩,?_,?_,?_,?_,?_⟩,h.matrixHigh,h.targetHigh,rfl,
    ha,(stable 131 (by decide)).trans h.grid.depth,he,hb,hq,h.positive,?_,ret.live⟩,last,
    fun i l _ => hi i (by omega)⟩
  · exact ⟨r₀,r₁,r₂,r₃,h.bounds.matrixEnd,h.bounds.targetEnd,h.bounds.movesEnd,h.bounds.rootsEnd⟩
  · intro i j;exact (hi _ (by unfold actual; dsimp; omega)).trans (h.matrix i j)
  · intro i;exact (hi _ (by unfold actual; dsimp; omega)).trans (h.target i)
  · intro i a eq j;exact (hi _ (by unfold actual; dsimp; omega)).trans (h.moves i a eq j)
  · intro i a eq j;exact (hi _ (by unfold actual; dsimp; omega)).trans (h.rows i a eq j)
  · intro i hi';exact (hi _ (by change plan.free ≤ i at hi';omega)).trans (h.tail i hi')

#print axioms program
#print axioms length
#print axioms prefix_run
end CVPRelease.ListFuel

namespace CVPRelease.ListFuel
open LinftySVP.Algorithm (Program State)
open Spec (Basis Coeff)
open FlagImage (Local)
open CorrSpace (Plan)

variable {m n p a d x y : ℕ} {H : Program} {A : Basis m n} {t : Fin m → ℚ}
    {us raw : List (Coeff n)} {b q : ℤ} {s : State} {plan : Plan}

def price (plan : Plan) (A : Basis m n) (t : Fin m → ℚ) (us raw : List (Coeff n))
    (p a d x y : ℕ) (b q : ℤ) (pc : ℕ) :=
  cost A t p a d x y b q pc +
    ListReturn.price (actual plan A d x y) A t us raw a d b q (pc+107)

theorem execute (h : Start plan A t us raw p a d x y b q s)
    (site : Guest.Placed H s.pc (program s.pc)) :
    let out := Lists.finish A t ((x:ℚ)/y) ((b:ℚ)/q) d a us raw
    ∃ z, Local H s z (price plan A t us raw p a d x y b q s.pc) ∧
      z.pc = s.pc+790 ∧ z.mem 41 = (out.length:ℤ) ∧
      Edge.TableAt z.mem (z.mem 218).toNat out.get ∧ TrimRAM.readRows n z.mem = out ∧
      Guest.Clean (z.mem 248).toNat z.mem ∧ FlagBank.Before plan.free s.mem z.mem := by
  intro out
  obtain ⟨v,first,pc,ready,pl,keep⟩ := prefix_run h site
  obtain ⟨z,last,endAt,len,_,data,eq,ptr,free,fr⟩ := ListReturn.execute ready pl
  rw [pc] at last endAt
  exact ⟨z,first.join last,by omega,len,data,eq,by rw [ptr,Int.toNat_natCast]; exact free,
    keep.seq fr le_rfl⟩

#print axioms execute
end CVPRelease.ListFuel
