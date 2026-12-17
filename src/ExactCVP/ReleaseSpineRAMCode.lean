import ExactCVP.ReleaseNextNorm
import ExactCVP.ReleaseSpine
import ExactCVP.ReleaseGramRebase

/-!
# A single fixed projection loop

The five WindowStep ports retain their original meaning. Register 217 is the
destination cursor, 218 is the number of complete records, and 219 is one
while the loop is active. Each store is followed by an addition consuming
the stored word. This lets the local image checker certify indirect accesses.
The rank-zero arm implements the sentinel choice of the empty search.
-/

namespace CVPRelease.SpineRAM

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LevelReuse (Cache)
open PickScan (Fraction)
open WindowStep (inputBits)

variable {n a d j l F : ℕ} {C : Cache n} {p : Fraction} {P : Program}

/-- One word and one cursor increment. -/
def push (r : Fin 256) : Text :=
  .seq (.atom (.store r[217] r))
    (.seq (.atom (.add r[220] r r)) (.atom (.add r[217] r[217] r[219])))

def emit : List (Fin 256) → Text
  | [] => .skip
  | r :: rs => .seq (push r) (emit rs)

def sources : List (Fin 256) := [r[211], r[212], r[213], r[50], r[51], r[55]]

def save : Text := .seq (emit sources) (.atom (.add r[218] r[218] r[219]))

def empty : Text :=
  .seq (.atom (.const r[50] 0))
    (.seq (.atom (.const r[51] 0)) (.atom (.const r[55] 1)))

def select : Text := .ifPos r[205] NextNorm.text empty

/-- A full cut clears the loop flag and skips all three reloads. -/
def advance : Text := .ifPos r[55] (.atom (.const r[219] 0)) NextNorm.reload

def body : Text := .seq select (.seq save advance)
def loop : Text := .whilePos r[219] body
def init : Text := .seq (.atom (.const r[218] 0)) (.atom (.const r[219] 1))
def text : Text := .seq init loop
def program (pc : ℕ) : Program := fragment ctl (lowered text) pc
def host (before after : Program) : Program := before ++ (program before.length ++ after)

theorem select_size : (lowered select).size = 197 := rfl
theorem save_size : (lowered save).size = 19 := rfl
theorem advance_size : (lowered advance).size = 7 := rfl
theorem body_size : (lowered body).size = 223 := rfl
theorem loop_size : (lowered loop).size = 228 := rfl
theorem text_size : (lowered text).size = 230 := rfl
theorem program_length (pc : ℕ) : (program pc).length = 230 := by
  rw [program, LinftySVP.Algorithm.Structured.fragment_length, text_size]

theorem clean : coinFree (lowered text) = true := rfl

private theorem checked_call (pc : ℕ) : VarianceRAM.checked (NextNorm.program pc) = true := by
  rw [NextNorm.image, WindowStep.image]
  apply WindowStep.checked_concat _ rfl
  apply WindowStep.checked_concat _ rfl
  apply WindowStep.checked_concat rfl
  change VarianceRAM.checked (fragment ctl (.seq (lowered PickLoop.prepare)
    (lowered PickLoop.candidates)) (pc+15)) = true
  rw [LinftySVP.Algorithm.Structured.fragment_seq]
  exact WindowStep.checked_concat rfl rfl

theorem checked : VarianceRAM.checked (CenterRAM.image text) = true := by
  change VarianceRAM.checked (fragment ctl (.seq (lowered init)
    (.whilePos 219 (.seq (.ifPos 205 (lowered NextNorm.text) (lowered empty))
      (lowered (.seq save advance))))) 0) = true
  rw [LinftySVP.Algorithm.Structured.fragment_seq, LinftySVP.Algorithm.Structured.fragment_whilePos,
    LinftySVP.Algorithm.Structured.fragment_seq, LinftySVP.Algorithm.Structured.fragment_ifPos]
  apply WindowStep.checked_concat rfl
  apply WindowStep.checked_concat _ rfl
  apply WindowStep.checked_concat rfl
  apply WindowStep.checked_concat _ rfl
  exact WindowStep.checked_concat rfl (checked_call _)

theorem host_at (before after : Program) :
    At (host before after) before.length (program before.length) := by
  have h := (At.self (before ++ (program before.length ++ after))).right.left
  rw [Nat.zero_add] at h
  exact h

/-- Relative addresses of the single call site and the single reload site. -/
theorem sites (code : At P j (program j)) :
    At P (j+11) (NextNorm.program (j+11)) ∧
    At P (j+222) (NextNorm.reloadProgram (j+222)) := by
  have site : At P (j+2) (fragment ctl (.whilePos 219 (lowered body)) (j+2)) := code.second
  have inner : At P (j+5) (fragment ctl (lowered body) (j+5)) := site.whileParts.2.2.1
  have choose : At P (j+5) (fragment ctl (lowered select) (j+5)) := inner.first
  have next : At P (j+221) (fragment ctl (lowered advance) (j+221)) := inner.second.second
  exact ⟨(Returning.if_parts choose).2.2.2, (Returning.if_parts next).2.1⟩

/-- A stride of six allows backwards traversal from the returned cursor. -/
def top (d l : ℕ) := d + 6*l

def bankWrites : Finset ℕ :=
  NextNorm.writes ∪ NextNorm.reloadWrites ∪ {217,218,219,220}

def writes (d l : ℕ) := bankWrites ∪ rg d (6*l)

theorem mem_bank {r : ℕ} : r ∈ bankWrites ↔
    r ∈ NextNorm.writes ∨ (211 ≤ r ∧ r ≤ 213) ∨ (217 ≤ r ∧ r ≤ 220) := by
  simp only [bankWrites, NextNorm.reloadWrites, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, NextNorm.mem_writes]
  omega

theorem mem_writes {r : ℕ} : r ∈ writes d l ↔
    r ∈ bankWrites ∨ d ≤ r ∧ r < top d l := by
  simp only [writes, Finset.mem_union, mem_rg, top]

theorem bank_low {r : ℕ} (h : r ∈ bankWrites) : r ≤ 256 := by
  rw [mem_bank, NextNorm.mem_writes] at h
  omega

theorem ctrl (d l : ℕ) : ctl ∈ writes d l := by
  simp [mem_writes, mem_bank, NextNorm.mem_writes, show ctl = 256 from rfl]

theorem call_sub (d l : ℕ) : NextNorm.writes ⊆ writes d l :=
  fun _ h => mem_writes.mpr (.inl (mem_bank.mpr (.inl h)))

theorem reload_sub (d l : ℕ) : NextNorm.reloadWrites ⊆ writes d l :=
  fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))

/-- Reservations do not require zeroed memory. Either order of the
cache and the output area in high memory is allowed. -/
structure Layout (a d n : ℕ) : Prop where
  high : 257 ≤ a
  dest : 257 ≤ d
  separate : apart a (CacheRAM.cells n) d (6*(n+1))

def window (a d n F : ℕ) : Window :=
  ⟨258, max (WindowStep.ceiling a n 0) (max (top d (n+1)) 257),
    WindowStep.dataBudget F (ScalarBounds.bits n), by decide⟩

def ticks (n F : ℕ) := 2 + ((n+1)*(NextNorm.stepBudget n F + 34) + 3)

theorem room (a d n F : ℕ) : 256 < (window a d n F).hi := by
  exact lt_of_lt_of_le (by decide : 256 < 257) ((le_max_right ..).trans (le_max_right ..))

theorem dest_room (a d n F : ℕ) : top d (n+1) ≤ (window a d n F).hi :=
  (le_max_left ..).trans (le_max_right ..)

theorem call_room {h : ℕ} (hh : h ≤ n) (fit : inputBits C p ≤ F) :
    WindowStep.Room (window a d n F) a h C p (NextNorm.workingBits n F) :=
  let old := NextNorm.shared_room a hh fit
  ⟨old.top.trans (le_max_left ..), old.wide, old.size⟩

theorem word_room (a d n F : ℕ) : F ≤ ((window a d n F).env 0).width := by
  simp only [window, Window.env, WindowStep.dataBudget, WindowStep.width]
  omega

/-- At rank zero the score table is empty and the specified index is zero. -/
theorem empty_index (xs : Fin 0 → ℚ) (v : ℚ) : (Spine.call xs 0 v 0).result.index = 0 :=
  rfl

#print axioms push
#print axioms emit
#print axioms program
#print axioms checked
#print axioms sites
#print axioms window
#print axioms ticks

end CVPRelease.SpineRAM
