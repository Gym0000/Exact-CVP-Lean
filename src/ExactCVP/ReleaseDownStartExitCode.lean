import ExactCVP.ReleaseDownStartEndpoint

/-! # Reloading two signed fields from a saved root descriptor -/

namespace CVPRelease.DownStart

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open CVPBase (gsLengthSq)
open GramCore (Data Column)
open GramRebase (cache)
open Spec (Basis Coeff)
open LevelReuse (Cache)
open PickScan (Fraction)
open WindowStep (inputBits)
open Spine (plan)
open SpineRAM (top)
open FlagImage (Local)

variable {m n a d g L j : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v : Memory}
  {C : Cache n} {sq : Fin n → ℚ} {entry mid z : State} {P : Program}

open SpineRise (Exec Path fetch fetchWrites)
open LinftySVP.Algorithm.Structured.Op renaming eval → opEval, instruction → opInstr,
  writeAddress → opWrite

variable {i k f ch b c w : ℕ} {xs : List (Coeff (n-k))}

/-- The only two high addresses read by the exit. -/
def firstField (d : ℕ) := d-14+7

def exitLinks : List Transfers.Link :=
  [(r[140],r[161]), (r[141],r[161]), (r[144],r[173]), (r[146],r[164]),
   (r[147],r[20]), (r[180],r[162]), (r[181],r[163]), (r[184],r[166])]

def seekOps : Ops :=
  [.const r[145] 4, .const r[23] 1, .const r[24] 14, .const r[25] 0,
   .sub r[148] r[217] r[24], .const r[24] 7, .add r[26] r[148] r[24]]

def fieldRegs : List (Fin 256) := [r[142],r[143]]

def exitText : Text := .seq (block (Transfers.ops exitLinks))
  (.seq (block seekOps) (fetch fieldRegs))

def exitProgram (pc : ℕ) : Program := fragment ctl (lowered exitText) pc

theorem exit_size : (lowered exitText).size = 22 := rfl
theorem exit_length (pc : ℕ) : (exitProgram pc).length = 22 := by
  rw [exitProgram,LinftySVP.Algorithm.Structured.fragment_length,exit_size]

theorem exit_coin_free : coinFree (lowered exitText) = true := rfl
theorem exit_checked : VarianceRAM.checked (CenterRAM.image exitText) = true := rfl

def seekWrites : Finset ℕ := {23,24,25,26,145,148}
def exitWrites := Transfers.touched exitLinks ∪ (seekWrites ∪ fetchWrites fieldRegs)

theorem mem_exit {r : ℕ} : r ∈ exitWrites ↔
    r = 20 ∨ (23 ≤ r ∧ r ≤ 26) ∨ (140 ≤ r ∧ r ≤ 148) ∨
    r = 180 ∨ r = 181 ∨ r = 184 := by
  simp [exitWrites,Transfers.touched,Transfers.writes,Transfers.dest,exitLinks,seekWrites,
    SpineRise.mem_fetch,fieldRegs]
  omega

theorem exit_keep (fr : SameOutside exitWrites u v) (r : ℕ)
    (keep : 160 ≤ r ∧ r ≤ 179 ∨ 185 ≤ r) : v r = u r :=
  fr r (by rw [mem_exit];omega)

/-- This width uses only source operands. In particular old values at 148,
188, 205 and all output and scratch cells contribute nothing. -/
def exitWidth (d : ℕ) (u : Memory) :=
  bits (u 161) + bits (u 173) + bits (u 164) + bits (u 162) + bits (u 163) +
  bits (u 166) + bits (u (firstField d)) + bits (u (firstField d+1))

def exitWindow (d w : ℕ) : Window := ⟨258,d,w,by decide⟩

def exitCost (d w L : ℕ) := ReverseRAM.charge (max d L).size w 22

theorem exit_cost_eq (d w L : ℕ) :
    exitCost d w L = (1 + 3*(max d L).size + (w+(max d L).size+3)^2)*22 := rfl

theorem exit_valid : Transfers.valid exitLinks := by
  simp [Transfers.valid,exitLinks,Transfers.src,Transfers.dest,List.nodup_cons]

theorem exit_bounded (d : ℕ) (u : Memory) :
    Transfers.bounded exitLinks (exitWidth d u) u := by
  simp only [Transfers.bounded,exitLinks,List.forall_mem_cons,List.not_mem_nil,
    IsEmpty.forall_iff,implies_true,and_true]
  change bits (u 161) ≤ _ ∧ bits (u 161) ≤ _ ∧ bits (u 173) ≤ _ ∧ bits (u 164) ≤ _ ∧
    bits 0 ≤ _ ∧ bits (u 162) ≤ _ ∧ bits (u 163) ≤ _ ∧ bits (u 166) ≤ _
  rw [show bits 0 = 0 from rfl]
  unfold exitWidth
  omega

/-- Raw signed port equations. The only address arithmetic concerns 217. -/
structure ExitWords (d : ℕ) (u v : Memory) : Prop where
  descriptor : v 148 = ((d-14 : ℕ) : ℤ)
  rank : v 140 = u 161
  current : v 141 = u 161
  split : v 142 = u (d-14+7)
  cap : v 143 = u (d-14+8)
  index : v 144 = u 173
  confidence : v 145 = 4
  frontier : v 146 = u 164
  mode : v 147 = 0
  cols : v 180 = u 162
  scale : v 181 = u 163
  base : v 184 = u 166

structure Primed (d : ℕ) (v : Memory) : Prop where
  descriptor : v 148 = ((d-14 : ℕ) : ℤ)
  confidence : v 145 = 4
  pointer : v 26 = (firstField d : ℤ)
  one : v 23 = 1
  zero : v 25 = 0

theorem seek_path (high : 279 ≤ d) (ptr : u 217 = (d : ℤ)) :
    Exec (exitWindow d w) (firstField d) (firstField d+2) seekWrites
      (block seekOps) u 7 (Primed d) := by
  let W := exitWindow d w
  have limit : d ≤ W.hi := le_rfl
  have four : bits 4 ≤ (W.env 0).width := address_word (i := 4) (by omega)
  have one := WarmTargets.one_width W
  have len : bits 14 ≤ (W.env 0).width := address_word (i := 14) (by omega)
  have seven : bits 7 ≤ (W.env 0).width := address_word (i := 7) (by omega)
  have wp : addressBits d ≤ (W.env 0).width := address_word limit
  have base : addressBits (d-14) ≤ (W.env 0).width := address_word (by omega)
  have sub : (d : ℤ) - 14 = ((d-14 : ℕ) : ℤ) := by omega
  change Exec W _ _ _ _ _ _ _
  refine Exec.block seekOps ?_ ?_ rfl rfl ?_
  · simp [seekOps, safeBlock, safeOp, Named.Op.lower, opInstr, opEval, operands,
      memoryAddresses, Finsupp.update_apply, ptr, four, one, len, seven, wp, sub, base]
    omega
  · simp [seekOps, writesIn, Named.Op.lower, opWrite,seekWrites]
  · constructor <;> simp [seekOps,evalBlock,Named.Op.lower,opEval,Finsupp.update_apply,
      ptr,sub,firstField]

theorem copies (high : 279 ≤ d) (u : Memory) :
    Exec (exitWindow d (exitWidth d u)) (firstField d) (firstField d+2)
      (Transfers.touched exitLinks) (block (Transfers.ops exitLinks)) u 9
      (Transfers.loaded exitLinks u) := by
  obtain ⟨v,mv,out⟩ := Transfers.prepare exit_valid (exit_bounded d u)
  have e := mv.exactRun (n:=9) rfl
  have h : Trace (ScheduleRAM.window (exitWidth d u)) (Transfers.touched exitLinks)
      (block (Transfers.ops exitLinks)) u v 9 := ⟨e.steps,e.frame,e.writes⟩
  have wide := SpineRise.lift_trace (V := exitWindow d (exitWidth d u)) h
    (show 258 ≤ d by omega) le_rfl
  exact ⟨v,Path.direct wide rfl rfl,out⟩

theorem exit_path (high : 279 ≤ d) (ptr : u 217 = (d : ℤ)) :
    Exec (exitWindow d (exitWidth d u)) (firstField d) (firstField d+2)
      exitWrites exitText u 22 (ExitWords d u) := by
  let W := exitWindow d (exitWidth d u)
  have lo : 257 ≤ firstField d := by unfold firstField; omega
  have room : firstField d+2 ≤ W.hi := by change firstField d+2 ≤ d; unfold firstField; omega
  obtain ⟨x,move,copy⟩ := copies high u
  obtain ⟨y,seek,prime⟩ := seek_path (w := exitWidth d u) high
    ((move.frame 217 (by decide)).trans ptr)
  have read (r : ℕ) (hr : 257 ≤ r) : y r = u r := by
    refine (seek.frame r ?_).trans (move.frame r ?_)
    · simp [seekWrites];omega
    · simp [Transfers.touched,Transfers.writes,exitLinks,Transfers.dest];omega
  have row : WordsAt y (firstField d) [u (firstField d),u (firstField d+1)] := by
    simp only [wordsAt_cons,wordsAt_nil,and_true]
    exact ⟨read _ lo,read _ (by omega)⟩
  have small : ∀ t ∈ [u (firstField d),u (firstField d+1)], bits t ≤ (W.env 0).width := by
    have le : exitWidth d u ≤ (W.env 0).width := by simp [W,exitWindow,Window.env];omega
    unfold exitWidth at le
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl | rfl) <;> omega
  obtain ⟨v,loads,data⟩ := SpineRise.fetch_path fieldRegs (by simp [fieldRegs]) (by decide)
    rfl row small lo le_rfl (show firstField d+fieldRegs.length ≤ firstField d+2 from le_rfl)
    room prime.pointer prime.one prime.zero
  change [v 142,v 143] = [_,_] at data
  simp only [List.cons.injEq,and_true] at data
  have keep (r : ℕ) (hr : 140 ≤ r ∧ r ≤ 141 ∨ r = 144 ∨ r = 146 ∨ r = 147 ∨ 180 ≤ r) :
      v r = x r := by
    refine (loads.frame r ?_).trans (seek.frame r ?_)
    · simp [SpineRise.mem_fetch,fieldRegs];omega
    · simp [seekWrites];omega
  have first := move.mono (show Transfers.touched exitLinks ⊆ exitWrites from Finset.subset_union_left)
  have next := seek.mono (show seekWrites ⊆ exitWrites by decide)
  have last := loads.mono (show fetchWrites fieldRegs ⊆ exitWrites by decide)
  refine ⟨v,first.seq (next.seq last),⟨(loads.frame 148 (by decide)).trans prime.descriptor,
    ?_,?_,data.1,data.2,?_,(loads.frame 145 (by decide)).trans prime.confidence,
    ?_,?_,?_,?_,?_⟩⟩
  all_goals rw [keep _ (by decide)]
  exacts [copy (r[140],r[161]) (by decide),copy (r[141],r[161]) (by decide),
    copy (r[144],r[173]) (by decide),copy (r[146],r[164]) (by decide),
    copy (r[147],r[20]) (by decide),copy (r[180],r[162]) (by decide),
    copy (r[181],r[163]) (by decide),copy (r[184],r[166]) (by decide)]

#print axioms exitLinks
#print axioms seekOps
#print axioms fieldRegs
#print axioms exitText
#print axioms exitProgram
#print axioms exit_checked
#print axioms exit_path
end CVPRelease.DownStart
