import ExactCVP.ReleaseMatrixDraw
import ExactCVP.ReleaseLeafPorts
import ExactCVP.ReleaseForestArgs
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseTransfers

/-! # The placed tree prefix and its two register copies -/

namespace CVPRelease.TreeHead

open LinftySVP.Algorithm (Memory State Program bits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber
open EndLeaf (Request)

open Transfers (Link touched valid ops)

/-- Keep the caller's seven fields across both calls. The hole at 163
is filled only when the physical matrix pointer is available. -/
def save : List Link :=
  [(⟨160,by decide⟩,⟨100,by decide⟩), (⟨161,by decide⟩,⟨101,by decide⟩),
   (⟨162,by decide⟩,⟨102,by decide⟩), (⟨164,by decide⟩,⟨116,by decide⟩),
   (⟨165,by decide⟩,⟨117,by decide⟩), (⟨166,by decide⟩,⟨118,by decide⟩),
   (⟨167,by decide⟩,⟨119,by decide⟩)]

/-- Copy the three results of MatrixDraw, the mark count and the nine
durable parameters. Neither copy reads its own targets. -/
def wire : List Link :=
  [(⟨163,by decide⟩,⟨105,by decide⟩), (⟨221,by decide⟩,⟨150,by decide⟩),
   (⟨223,by decide⟩,⟨151,by decide⟩), (⟨224,by decide⟩,⟨152,by decide⟩),
   (⟨225,by decide⟩,⟨153,by decide⟩), (⟨226,by decide⟩,⟨154,by decide⟩),
   (⟨227,by decide⟩,⟨113,by decide⟩), (⟨228,by decide⟩,⟨155,by decide⟩),
   (⟨229,by decide⟩,⟨118,by decide⟩), (⟨230,by decide⟩,⟨103,by decide⟩),
   (⟨251,by decide⟩,⟨156,by decide⟩), (⟨252,by decide⟩,⟨157,by decide⟩),
   (⟨254,by decide⟩,⟨158,by decide⟩)]

def tail : Text := .seq (block (ops wire)) LeafPorts.text
def drawAndTail : Text := .seq MatrixDraw.text tail
def text : Text := .seq (block (ops save)) drawAndTail
def image (pc : ℕ) : Program := fragment ctl (lowered text) pc

theorem text_size : (lowered text).size = 165 := rfl
theorem image_length (pc : ℕ) : (image pc).length = 165 := by
  rw [image, LinftySVP.Algorithm.Structured.fragment_length, text_size]

theorem save_valid : valid save := by
  simp [valid, save, Transfers.dest, Transfers.src]

theorem wire_valid : valid wire := by
  simp [valid, wire, Transfers.dest, Transfers.src]

theorem mem_save {i : ℕ} :
    i ∈ touched save ↔ i = 20 ∨ 160 ≤ i ∧ i ≤ 167 ∧ i ≠ 163 := by
  simp only [touched, Transfers.writes, Finset.mem_insert, List.mem_toFinset, save,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Transfers.dest]
  omega

theorem mem_wire {i : ℕ} :
    i ∈ touched wire ↔ i = 20 ∨ i = 163 ∨ i = 221 ∨ (223 ≤ i ∧ i ≤ 230) ∨
      i = 251 ∨ i = 252 ∨ i = 254 := by
  simp only [touched, Transfers.writes, Finset.mem_insert, List.mem_toFinset, wire,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Transfers.dest]
  omega

/-- The resources written by the entire image, including control writes. -/
def writes (a : MatrixDraw.Params) :=
  touched save ∪ (MatrixDraw.writes a ∪ (touched wire ∪ LeafPorts.writes))

theorem placement {P : Program} {pc : ℕ} (site : At P pc (image pc)) :
    Guest.Placed P pc (Transfers.program save pc) ∧
    At P (pc+8) (MatrixDraw.code (pc+8)) ∧
    Guest.Placed P (pc+116) (Transfers.program wire (pc+116)) ∧
    At P (pc+130) (LeafPorts.image (pc+130)) :=
  ⟨site.first,site.second.first,site.second.second.first,site.second.second.second⟩

#print axioms save
#print axioms wire
#print axioms text
#print axioms image
#print axioms placement
#print axioms save_valid
#print axioms wire_valid

end CVPRelease.TreeHead
