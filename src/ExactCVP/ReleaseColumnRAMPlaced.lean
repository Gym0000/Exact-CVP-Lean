import ExactCVP.ReleaseColumnRAMExecution

/-!
# The three consecutive placed calls

The first six instructions establish the kernel descriptors at pc+6.
The integer table is ready at pc+36. The cache returns at pc+69.
Each part has a separate frame on the original host path.
-/

namespace CVPRelease.ColumnRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open CVP.Parameters (Schedule)

open LinftySVP.Algorithm (WellFormed space)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

open SafeStart (free)
variable {m n k : ℕ} {P : Program} {x a b z y : State} {B : Basis m n} {t : Fin m → ℚ}
  {c : Schedule}

structure Cuts (c : Schedule) (B : Basis m n) (t : Fin m → ℚ)
    (P : Program) (x a b z : State) : Prop where
  memory : Stages c B t x.mem a.mem b.mem z.mem
  init : Execution (window (cvpBits B t).length m n) P x a (block descriptorOps) 6 descriptorWrites
  kernel : Execution (window (cvpBits B t).length m n) P a b DenomRAM.denomText
    (DenomRAM.ticks (m*n+m)) (DenomRAM.writes (free (cvpBits B t).length m n) (m*n+m))
  copy : Execution (window (cvpBits B t).length m n) P b z transposeText
    (transposeTicks m n) (transposeWrites (free (cvpBits B t).length m n + (m*n+m)) (m*n+m))

structure Placed (c : Schedule) (B : Basis m n) (t : Fin m → ℚ)
    (P : Program) (x z : State) : Prop where
  exec : Execution (window (cvpBits B t).length m n) P x z phaseText (ticks m n)
    (writes (free (cvpBits B t).length m n) (m*n+m))
  cuts : ∃ a b, Cuts c B t P x a b z

/-- Any live placement of the single fixed text. This uses only memory
facts at the handoff and does not require normalized incoming clocks. -/
theorem phase_placed (entry : Entry c B t x.mem) (live : x.halted = false)
    (here : At P x.pc (code x.pc)) : ∃ z, Placed c B t P x z := by
  obtain ⟨u, v, w, path⟩ := stages entry
  change At P x.pc (fragment ctl (lowered (.seq (block descriptorOps)
    (.seq DenomRAM.denomText transposeText))) x.pc) at here
  obtain ⟨a, ma, init⟩ := path.init.placed live here.first
  subst u
  have rest : At P a.pc (fragment ctl (lowered (.seq DenomRAM.denomText transposeText)) a.pc) :=
    init.pc ▸ here.second
  obtain ⟨b, mb, kernel⟩ := path.kernel.placed init.live rest.first
  subst v
  have last : At P b.pc (transposeCode b.pc) := kernel.pc ▸ rest.second
  obtain ⟨z, mz, copy⟩ := path.copy.placed kernel.live last
  subst w
  let p := free (cvpBits B t).length m n
  let l := m*n+m
  have first : descriptorWrites ⊆ writes p l := Finset.subset_union_left
  have mid : DenomRAM.writes p l ⊆ writes p l :=
    Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right
  have after : transposeWrites (p+l) l ⊆ writes p l :=
    Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right
  have tail := (kernel.enlarge mid).seq (copy.enlarge after) rest
  exact ⟨z, (init.enlarge first).seq tail here, a, b, path, init, kernel, copy⟩

namespace Cuts
variable (h : Cuts c B t P x a b z)
include h

theorem arguments :
    run P 6 x = PMF.pure a ∧ a.pc = x.pc+6 ∧ a.halted = false ∧
    DenomRAM.Args (x.mem 208).toNat (x.mem 206).toNat (m*n+m) a.mem ∧
    a.mem 219 = x.mem 210 ∧ WordsAt a.mem (x.mem 208).toNat ((Input.fields B t).drop 2) :=
  ⟨h.init.law, h.init.pc, h.init.live, h.memory.setup.actual h.memory.entry⟩

/-- The denominator routine is physically embedded at a.pc. Its own
indirect-read schedule and pass boundary concern this same return b. -/
theorem denominator :
    let L := (cvpBits B t).length
    DenomRAM.Placed (window L m n) P a b (x.mem 208).toNat (x.mem 206).toNat
      (DenomRAM.pairs B t) := by
  intro L
  have e := h.memory.entry
  rw [e.pointers.matrix, e.ready.firstFree, Int.toNat_natCast, Int.toNat_natCast]
  obtain ⟨y, path, _, _⟩ := DenomRAM.public_placed (denom_layout L m n)
    h.memory.setup.args h.memory.setup.data le_rfl h.kernel.start h.kernel.here
  have same := path.member
  rw [h.kernel.law, PMF.mem_support_pure_iff] at same
  exact same ▸ path

theorem before_copy :
    run P (6+DenomRAM.ticks (m*n+m)) x = PMF.pure b ∧
      b.pc = x.pc+36 ∧ b.halted = false ∧ DenomRAM.Prepared B t (x.mem 206).toNat b.mem ∧
      At P b.pc (transposeCode b.pc) := by
  have pa : a.pc = x.pc+6 := h.init.pc
  have pb : b.pc = a.pc+30 := h.kernel.pc
  rw [h.memory.entry.ready.firstFree, Int.toNat_natCast]
  exact ⟨(h.init.resume _).trans h.kernel.law, by omega, h.kernel.live, h.memory.row, h.copy.here⟩

/-- From the second breakpoint on, every prefix still supports scoring. -/
theorem scoring_at (hi : k ≤ transposeTicks m n) (hy : y ∈ (run P k b).support) :
    DenomRAM.Prepared B t (x.mem 206).toNat y.mem := by
  rw [h.memory.entry.ready.firstFree, Int.toNat_natCast]
  exact prepared_keep h.memory.row (free_high ..) (h.copy.frame_at hi hy)

end Cuts

namespace Placed
variable (h : Placed c B t P x z)
include h

theorem entry : Entry c B t x.mem := by
  obtain ⟨_, _, cut⟩ := h.cuts
  exact cut.memory.entry

theorem result :
    let p := (x.mem 206).toNat
    Result c B t x.mem p (p+(m*n+m)) z.mem := by
  obtain ⟨_, _, cut⟩ := h.cuts
  dsimp only
  rw [h.entry.ready.firstFree, Int.toNat_natCast]
  exact cut.memory.result

theorem law : run P (ticks m n) x = PMF.pure z := h.exec.law
theorem pc : z.pc = x.pc+69 := h.exec.pc
theorem live : z.halted = false := h.exec.live

theorem prefixIn : PrefixIn phaseText x.mem (ticks m n)
    (writes (x.mem 206).toNat (m*n+m)) := by
  rw [h.entry.ready.firstFree, Int.toNat_natCast]
  exact h.exec.trace.writes

theorem frame_at (hi : k ≤ ticks m n) (hy : y ∈ (run P k x).support) :
    SameOutside (writes (x.mem 206).toNat (m*n+m)) x.mem y.mem ∧ Protected c B t x.mem y.mem := by
  rw [h.entry.ready.firstFree, Int.toNat_natCast]
  have f := h.exec.frame_at hi hy
  exact ⟨f, h.entry.protected f⟩

theorem resume (fuel : ℕ) : run P (ticks m n+fuel) x = run P fuel z := h.exec.resume fuel

theorem runs :
    let p := (x.mem 206).toNat
    let l := m*n+m
    Runs (window (cvpBits B t).length m n) phaseText x.mem (ticks m n) (writes p l)
      (fun u => u = z.mem ∧ Result c B t x.mem p (p+l) u) := by
  intro p l
  exact ⟨z.mem, _, h.exec.trace.steps, le_rfl, ⟨rfl, h.result⟩,
    (h.frame_at le_rfl h.exec.member).1, h.prefixIn⟩

end Placed

theorem loaded_placed (h : Ports.Loaded c B t x) (here : At P 192 (code 192)) :
    ∃ z, Placed c B t P x z ∧ z.pc = 261 ∧ z.halted = false ∧ WellFormed z := by
  obtain ⟨z, path⟩ := phase_placed (P := P) (entry_of_loaded h) h.live (by rw [h.pc]; exact here)
  exact ⟨z, path, by rw [path.pc, h.pc], path.live, Input.run_wellFormed h.well path.exec.member⟩

#print axioms phase_placed
#print axioms Cuts.denominator
#print axioms Cuts.scoring_at
#print axioms Placed.runs
#print axioms loaded_placed
end CVPRelease.ColumnRAM
