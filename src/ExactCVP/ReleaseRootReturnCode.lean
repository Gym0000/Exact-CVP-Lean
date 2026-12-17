import ExactCVP.ReleaseDirectPick
import ExactCVP.ReleaseForestRun
import ExactCVP.ReleaseListFuel
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseSpill
import ExactCVP.ReleaseFlagStage

/-!
# Two fixed adapters at the original rank

The low register list for restoration is in descriptor order. This lets
the very same spill loop do all fourteen assignments, including the
permutation of the physical ports. Only register 20 is temporary.
-/
namespace CVPRelease.RootReturn

open LinftySVP.Algorithm (Memory Program State bits addressBits run run_add)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open scoped RSA.Machine.Primitives
open Spill (Reg)
open FlagImage (Local)

def sources : List Reg :=
  [r[160],r[161],r[180],r[181],r[182],r[183],r[184],r[165],r[166],r[171],r[172],r[185],r[186],r[187]]
def ports : List Reg :=
  [r[120],r[121],r[130],r[122],r[123],r[124],r[125],r[131],r[136],r[132],r[133],r[137],r[138],r[139]]

theorem sources_ok : Spill.Valid 113 sources := by
  constructor
  · decide
  · simp [sources]

theorem ports_ok : Spill.Valid 148 ports := by
  constructor
  · decide
  · simp [ports]

def publish : Ops :=
  [.const r[20] 0, .add r[148] r[113] r[20],
   .const r[20] 14, .add r[113] r[113] r[20]]

def copy : Ops := Transfers.ops [(r[127],r[118]),(r[128],r[117]),(r[129],r[113])]

def saveOps : Ops := Spill.ops .save r[113] 0 sources ++ publish
def loadOps : Ops := Spill.ops .restore r[148] 0 ports ++ copy
def saveText : Text := block saveOps
def loadText : Text := block loadOps

def image (os : Ops) : Program := fragment ctl (lowered (block os)) 0
def save : Program := image saveOps
def reload : Program := image loadOps

def saveWrites (H : ℕ) := Spill.writes .save 113 H sources ∪ {20,113,148}
def loadWrites := Spill.writes .restore 148 0 ports ∪ {20,127,128,129}

theorem mem_save {H i : ℕ} : i ∈ saveWrites H ↔
    i = 20 ∨ i = 113 ∨ i = 148 ∨ H ≤ i ∧ i < H+14 := by
  rw [saveWrites,Finset.mem_union,Spill.mem_save]
  simp only [show sources.length = 14 from rfl, show (Spill.scratch 113).val = 20 from rfl,
    Finset.mem_insert, Finset.mem_singleton]
  omega

theorem mem_load {i : ℕ} : i ∈ loadWrites ↔
    i = 20 ∨ 120 ≤ i ∧ i ≤ 125 ∨ 127 ≤ i ∧ i ≤ 133 ∨ 136 ≤ i ∧ i ≤ 139 := by
  simp [loadWrites,Spill.mem_restore,ports,Spill.scratch]
  omega

theorem fixed (os : Ops) (pc : ℕ) :
    fragment ctl (lowered (block os)) pc = image os := WalkAdvance.block_fixed _ pc 0

theorem sizes : saveOps.length = 46 ∧ loadOps.length = 46 := by
  simp only [saveOps,loadOps,List.length_append,Spill.ops_length]
  exact ⟨rfl,rfl⟩

theorem lengths : save.length = 46 ∧ reload.length = 46 :=
  ⟨(ScheduleRAM.block_length _ 0).trans sizes.1, (ScheduleRAM.block_length _ 0).trans sizes.2⟩

theorem deterministic : RSA.Machine.Primitives.coinFree (lowered saveText) = true ∧
    RSA.Machine.Primitives.coinFree (lowered loadText) = true := ⟨rfl,rfl⟩

/-- Both blocks have a common clock bound. The only address width in
this polynomial is that of the first word past the descriptor. -/
def charge (w A : ℕ) := (1 + 3*A + (w+A+3)^2) * 46
def fee (H w : ℕ) := charge w (addressBits (H+14))
def window (H w : ℕ) := Spill.window H 14 w

theorem charge_mono {w v A B : ℕ} (a : w ≤ v) (b : A ≤ B) :
    charge w A ≤ charge v B :=
  Nat.mul_le_mul_right _ (Nat.add_le_add (by omega)
    (Nat.pow_le_pow_left (by omega) _))

variable {H w : ℕ} {os : Ops} {P : Program} {s z u : State} {E : Finset ℕ}
  {v : Memory}

/-- The exact run, operand checks, clock and physical prefixes have the
same endpoint in the enclosing image. -/
structure Paid (P : Program) (H w : ℕ) (os : Ops) (E : Finset ℕ) (s z : State) : Prop where
  start : s.halted = false
  site : Guest.Placed P s.pc (image os)
  cert : Spill.Checked (window H w) os s.mem z.mem E
  len : os.length = 46
  next : z.pc = s.pc+46
  path : Clear.Path P s z 46 (Clear.blockCharge os s.mem) E

theorem placed (c : Spill.Checked (window H w) os s.mem v E)
    (len : os.length = 46) (live : s.halted = false)
    (loc : Guest.Placed P s.pc (image os)) :
    ∃ z, Paid P H w os E s z ∧ z.mem = v := by
  have here : At P s.pc (fragment ctl (lowered (block os)) s.pc) := by
    rw [fixed]
    exact loc
  have size := (fragment_length ctl (lowered (block os)) 0).symm.trans
    ((ScheduleRAM.block_length os 0).trans len)
  obtain ⟨z,mem,pc,running,spans⟩ := c.exactRun.steps s rfl
  have actual := (spans P live here _ le_rfl).run
  have clock := Clear.block_time c.safe live here actual
  have pre := c.exactRun.writes P s rfl live here
  rw [size] at pc
  rw [len] at actual pre
  exact ⟨z,⟨live,loc,mem.symm ▸ c,len,pc,actual,running live,clock,pre⟩,mem⟩

namespace Paid
variable (h : Paid P H w os E s z)
include h

theorem library : Runs (window H w) (block os) s.mem 46 E (fun a => a = z.mem) ∧
    PrefixIn (block os) s.mem 46 E ∧ SameOutside E s.mem z.mem := by
  have p := h.cert.exactRun
  rw [h.len] at p
  exact ⟨p.runs rfl,p.writes,p.frame⟩

theorem frame {k : ℕ} (le : k ≤ 46) (seen : u ∈ (run P k s).support) :
    SameOutside E s.mem u.mem := h.path.writes.frame _ le _ seen

theorem time : z.time ≤ s.time + fee H w := by
  have bill := WalkAdvance.charge_bound h.cert.safe
  rw [h.len] at bill
  rw [h.path.time]
  exact Nat.add_le_add_left bill _

theorem localRun : Local P s z (fee H w) :=
  ⟨⟨46,Nat.le_mul_of_pos_left _ (by omega),h.path.run_eq⟩,h.time,h.path.live⟩

theorem resume (k : ℕ) : run P (46+k) s = run P k z := by
  rw [run_add,h.path.run_eq,PMF.pure_bind]

end Paid

#print axioms saveText
#print axioms loadText
#print axioms save
#print axioms reload
#print axioms placed
#print axioms Paid.library
#print axioms Paid.localRun

end CVPRelease.RootReturn
