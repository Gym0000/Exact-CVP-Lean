import ExactCVP.ReleaseGroupLoadBuild

/-! # Saving the producer parameters exactly once -/

namespace CVPRelease.GroupLoad

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt FitsTable)
open Split (IntTable)
open LabelMaterial (Pairs IdsAt idTable mids deltas)
open Spec (Coeff)
open Twice (Pair Cleared keepRows selectPairs)
open TileRows (chosen)
open DualDedup (Before sliceIDs sourceWidth pipelineWindow pipelineWrites pipelineTicks finish advance)
open DedupPayload (dataWidth)

open GroupSlice (records)
open GroupBuild (plan groups)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
variable {W : Window} {b : Bases} {r g m n u j k i a : ℕ} {s v z : Memory}
  {raw : List (Pair n)} {p : Pairs raw.length u} {A : IntTable u n}
  {C : Cleared m n} {h d : Coeff n} {P : Program} {t q : State}

variable {x : GroupBuild.Sources} {y w : ℕ} {Y : IntTable y n} {ids : Pairs r u}

/-- The initial cursor supplies zero for eight copies. No initial values
in the caller bank are needed. The build's count in 22 survives. -/
def saveOps : Ops :=
  [.const r[172] 0, .add r[165] r[210] r[172], .add r[166] r[221] r[172],
   .add r[167] r[201] r[172], .add r[168] r[204] r[172], .add r[169] r[224] r[172],
   .add r[170] r[229] r[172], .add r[171] r[230] r[172], .add r[173] r[249] r[172]]

def buildInit : Text := .seq GroupBuild.buildText (block saveOps)
def initProgram (pc : ℕ) : Program := fragment ctl (lowered buildInit) pc

theorem init_clean : coinFree (lowered buildInit) = true :=
  coinFree_seq GroupBuild.build_clean rfl

theorem init_size : (lowered buildInit).size = 424 := rfl

theorem init_length (pc : ℕ) : (initProgram pc).length = 424 := by
  rw [initProgram, LinftySVP.Algorithm.Structured.fragment_length, init_size]

theorem save_exact (space : GroupBuild.Space x u r y m n)
    (built : GroupBuild.Result x C A Y h ids v s) (room : (plan x r y m n).next ≤ W.hi) :
    let b := ofPlan (plan x r y m n)
    ∃ z, ExactRun W (block saveOps) s z 9 (rg 165 9) ∧
      Entry b 0 (records A ids) C A h (reindex A ids) z ∧ z 22 = (groups A ids : ℤ) := by
  let b := ofPlan (plan x r y m n)
  have high := from_build space built
  have l : Space b r (groups A ids) m := build_space space (GroupBuild.groups_le ..)
  have dim := built.input.ports.num
  have cnt := built.input.ports.count
  have sorted : s 201 = (b.sorted : ℤ) := built.order.slots.sorted.saved.args.dest
  have desc : s 204 = (b.desc : ℤ) := built.order.dest
  have pairs : s 224 = (b.pairs : ℤ) := built.input.ports.ids
  have mid : s 229 = (b.mid : ℤ) := built.material.original.mid
  have delta : s 230 = (b.delta : ℤ) := built.material.original.delta
  have free : s 249 = (b.F : ℤ) := built.next
  have safe : safeBlock W saveOps s := by
    have := l.high
    have := l.sorted.bound
    have := l.desc.bound
    have := l.pairs.bound
    have := l.mid.bound
    have := l.delta.bound
    have endpt : b.F ≤ W.hi := room
    have bound : m ≤ b.F := by
      have := space.first.bound
      change m ≤ (plan x r y m n).next
      rw [GroupBuild.plan_end]
      omega
    simp [saveOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, dim, cnt, sorted, desc, pairs, mid, delta, free]
    repeat' apply And.intro
    all_goals first | apply address_word; omega | omega
  have wr : writesIn (rg 165 9) saveOps s := by
    simp [saveOps, writesIn, Named.Op.lower, writeAddress, mem_rg]
  have path := ExactRun.ofBlock _ safe wr
  refine ⟨_, path, high.reenter (fun i hi _ => path.frame _ (by rw [mem_rg]; omega)) ?_,
    (path.frame 22 (by rw [mem_rg]; omega)).trans built.words.1⟩
  rw [GroupSlice.records_length]
  change Bank b r m 0 _
  constructor <;> simp [saveOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    dim, cnt, sorted, desc, pairs, mid, delta, free]

def initWrites (x : GroupBuild.Sources) (r y m n g : ℕ) :=
  GroupBuild.writes x r y m n g ∪ rg 165 9

/-- This producer works also when the raw stream is empty. Register 22 is
available to the caller for the initial loop test. -/
theorem build_then_save (space : GroupBuild.Space x u r y m n)
    (e : GroupBuild.Entry x C A Y h ids s) (bd : GroupBuild.Bounds w C A Y h) :
    let b := ofPlan (plan x r y m n)
    let U := GroupBuild.window x u r y m n w
    Runs U buildInit s (GroupBuild.ticks r y m n + 9) (initWrites x r y m n (groups A ids))
      (fun z => Entry b 0 (records A ids) C A h (reindex A ids) z ∧
        z 22 = (groups A ids : ℤ) ∧ ∃ v, GroupBuild.Result x C A Y h ids s v ∧
          ExactRun U (block saveOps) v z 9 (rg 165 9)) := by
  have room := GroupBuild.local_room x u r y m n w
  obtain ⟨v, k, bound, first, built⟩ := GroupBuild.build_path space room e bd
  obtain ⟨z, last, entry, cnt⟩ := save_exact space built room.endpt
  have path := DualDedup.append_exact first last
  exact ⟨z, _, path.steps, Nat.add_le_add_right bound _, ⟨entry, cnt, v, built, last⟩,
    path.frame, path.writes⟩

theorem init_placed (space : GroupBuild.Space x u r y m n)
    (e : GroupBuild.Entry x C A Y h ids t.mem) (bd : GroupBuild.Bounds w C A Y h)
    (live : t.halted = false) (code : At P t.pc (initProgram t.pc)) :
    let b := ofPlan (plan x r y m n)
    let U := GroupBuild.window x u r y m n w
    ∃ z k, DistinctRows.Placed U (t.pc+424) buildInit P t z k
        (GroupBuild.ticks r y m n + 9) (initWrites x r y m n (groups A ids)) ∧
      z.pc = t.pc+424 ∧ Entry b 0 (records A ids) C A h (reindex A ids) z.mem ∧
      z.mem 22 = (groups A ids : ℤ) := by
  obtain ⟨z, k, path, entry, cnt, _⟩ := DistinctRows.place_run
    (build_then_save space e bd) live code (L := t.pc+424) le_rfl
  exact ⟨z, k, path, path.pc, entry, cnt⟩

#print axioms saveOps
#print axioms buildInit
#print axioms initProgram
#print axioms save_exact
#print axioms build_then_save
#print axioms init_placed

end CVPRelease.GroupLoad
