import ExactCVP.ReleasePeelRAM
import ExactCVP.ReleaseTraverse
import ExactCVP.ReleaseForestBound

/-!
# A returning collector for one chronological peel

The direct registers used for scratch are 20 through 24 and compiler control
256. The live part of the loop has one load and one store. Its counter is
the actual number of coefficient words. Only the final two instructions
modify the controller, so a zero stride still credits every occurrence.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.AppendRoots
open CVP.IntegerAveraging
open LayerInit (Source Valid)
open EmitPairs (Trace forward)
open Edge (Log ExactRun loopLog)
open Chunks (Access blockLog indirect)

/-- Compute stride, write cursor, actual word count, one and read cursor. -/
def startOps : Ops :=
  [.const r[20] 15, .mul r[20] r[20] r[100], .add r[20] r[20] r[101],
   .mul r[23] r[117] r[20], .add r[23] r[118] r[23],
   .mul r[21] r[212] r[20], .const r[20] 1, .mul r[22] r[110] r[20]]

/-- The payload passes through register 24 without arithmetic. -/
def moveOps : Ops :=
  [.load r[24] r[22], .store r[23] r[24], .add r[22] r[22] r[20],
   .add r[23] r[23] r[20], .sub r[21] r[21] r[20]]

def closeOps : Ops := [.add r[117] r[117] r[212], .sub r[119] r[119] r[20]]

def copyLoop : Text := .whilePos r[21] (block moveOps)
def program : Text := .seq (block startOps) (.seq copyLoop (block closeOps))
def code (pc : ℕ) : Image := fragment ctl (lowered program) pc
def combined : Text := .seq PeelRAM.program program
def combinedCode (pc : ℕ) : Image := fragment ctl (lowered combined) pc

theorem clean : coinFree (lowered program) = true := rfl
theorem combined_clean : coinFree (lowered combined) = true :=
  coinFree_seq PeelRAM.program_clean clean

theorem size : (lowered program).size = 20 := rfl
theorem combined_size : (lowered combined).size = 964 := rfl

theorem length (pc : ℕ) : (code pc).length = 20 := by
  rw [code, LinftySVP.Algorithm.Structured.fragment_length, size]

theorem combined_length (pc : ℕ) : (combinedCode pc).length = 964 := by
  rw [combinedCode, LinftySVP.Algorithm.Structured.fragment_length, combined_size]

theorem sites {P : Image} {pc : ℕ} (h : At P pc (combinedCode pc)) :
    At P pc (PeelRAM.code pc) ∧ At P (pc+944) (code (pc+944)) :=
  ⟨h.first,h.second⟩

/-- Eight setup instructions, eight ticks per word including the taken
branch and back edge, three exit ticks and two controller instructions. -/
def ticks (t : ℕ) := 8 + ((t * (5+3) + 3) + 2)

theorem ticks_eq (t : ℕ) : ticks t = 8*t + 13 := by unfold ticks; omega

theorem ticks_le (count n : ℕ) : ticks (count*n) ≤ (count+1)*(8*n+13) := by
  rw [ticks_eq,Nat.succ_mul count,Nat.mul_add count,Nat.mul_left_comm count 8 n]
  omega

def scratch : Finset ℕ := rg 20 5 ∪ {256}
def writes (dst t : ℕ) : Finset ℕ := scratch ∪ {117,119} ∪ rg dst t

theorem mem_writes {q dst t : ℕ} :
    q ∈ writes dst t ↔ (20 ≤ q ∧ q < 25 ∨ q = 256) ∨ q = 117 ∨ q = 119 ∨
      dst ≤ q ∧ q < dst+t := by
  simp only [writes,scratch,Finset.mem_union,mem_rg,Finset.mem_insert,Finset.mem_singleton]
  omega

/-- The source and destination may meet at a common endpoint. -/
structure Slice (W : Window) (src dst t : ℕ) : Prop where
  high : 256 < dst
  before : dst+t ≤ src
  last : src+t ≤ W.hi

/-- Physical loop registers at a word boundary. -/
structure Live (left readPtr writePtr : ℕ) (v : Mem) : Prop where
  one : v 20 = 1
  count : v 21 = (left : ℤ)
  src : v 22 = (readPtr : ℤ)
  dst : v 23 = (writePtr : ℤ)

/-- One entry per dynamically executed instruction. -/
def moveLog (p q : ℕ) (x : ℤ) : Log :=
  [some (.read p x), some (.write q x), none, none, none]

def roundLog (src dst : ℕ) (m : Mem) {t : ℕ} (k : Fin t) : Log :=
  let i := (forward k).val
  moveLog (src+i) (dst+i) (m (src+i))

def schedule (src dst t : ℕ) (m : Mem) : Log :=
  List.replicate 8 none ++ (loopLog (n := t) (roundLog src dst m) t le_rfl ++ [none,none])

/-- Removing direct operations leaves exactly the forward load/store pairs. -/
theorem order (src dst t : ℕ) (m : Mem) :
    (schedule src dst t m).filterMap id =
      (List.finRange t).flatMap (fun i =>
        [.read (src+i.val) (m (src+i.val)), .write (dst+i.val) (m (src+i.val))]) := by
  simp only [schedule,List.filterMap_append]
  rw [show (List.replicate 8 (none : Option Access)).filterMap id = [] from rfl,
    show ([none,none] : Log).filterMap id = [] from rfl,List.nil_append,List.append_nil]
  exact EmitPairs.forward_loop (fun _ => rfl)

#print axioms clean
#print axioms size
#print axioms combined_size
#print axioms length
#print axioms combined_length
#print axioms ticks
#print axioms ticks_eq
#print axioms mem_writes
#print axioms startOps
#print axioms moveOps
#print axioms closeOps
#print axioms copyLoop
#print axioms program
#print axioms code
#print axioms combined
#print axioms combinedCode
#print axioms combined_clean
#print axioms sites
#print axioms ticks_le
#print axioms order

end CVPRelease.AppendRoots
