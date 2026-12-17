import ExactCVP.ReleaseGridRAMSchedule

/-! # Position-independent operand widths

Only jump targets move. A replay at PC zero has identical memory after
each tick, even though the two accumulated times and peaks may differ.
-/

namespace CVPRelease.GridRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

open LinftySVP.Algorithm (Instr step run_one step_deterministic deterministicState init)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.WordRAM.Compiler (InstructionBounds)

variable {W : Window} {s u : Memory} {P : Program} {x y v w : State} {k j pc : ℕ}

def moveJump (pc : ℕ) : Instr → Instr
  | .jmpPos r dest => .jmpPos r (pc+dest)
  | op => op

theorem code_shift (pc : ℕ) : code pc = (code 0).map (moveJump pc) := by
  rfl

def ordinary : Instr → Bool
  | .halt | .randBit _ => false
  | _ => true

theorem ordinary_code : (code 0).all ordinary = true := rfl

theorem ordinary_step {i : Instr} (ok : ordinary i = true) (live : x.halted = false)
    (fetch : P[x.pc]? = some i) : step P x = PMF.pure (deterministicState x i) := by
  apply step_deterministic _ _ _ live fetch
  · intro h
    rw [h] at ok
    contradiction
  · intro a h
    rw [h] at ok
    contradiction

theorem shifted_step {i : Instr} (pos : v.pc = pc+w.pc) (mem : v.mem = w.mem) :
    (deterministicState v (moveJump pc i)).pc = pc + (deterministicState w i).pc ∧
    (deterministicState v (moveJump pc i)).mem = (deterministicState w i).mem := by
  cases i <;> simp [deterministicState, FasterSVP.RAM.State.advance, moveJump,
    FasterSVP.RAM.Instr.exec, pos, mem, Nat.add_assoc]
  split <;> rfl

/-- A closed fragment with only ordinary deterministic opcodes and
position-independent direct registers. -/
def image (t : Text) (pc : ℕ) : Program := fragment ctl (lowered t) pc

structure Regular (t : Text) : Prop where
  shift : ∀ pc, image t pc = (image t 0).map (moveJump pc)
  plain : (image t 0).all ordinary = true

theorem regular : Regular text := ⟨code_shift, ordinary_code⟩

variable {t : Text}

theorem at_shift {i : Instr} (reg : Regular t) (here : At P x.pc (image t x.pc)) (pos : v.pc = x.pc+w.pc)
    (fetch : (image t 0)[w.pc]? = some i) : P[v.pc]? = some (moveJump x.pc i) := by
  have lt : w.pc < (image t 0).length := List.getElem?_eq_some_iff.mp fetch |>.choose
  rw [pos, here _ (by rwa [reg.shift, List.length_map]), reg.shift, List.getElem?_map, fetch]
  rfl

theorem replay (reg : Regular t) (path : Steps W t x.mem u k) (live : x.halted = false)
    (here : At P x.pc (image t x.pc)) (le : j ≤ k) (hv : v ∈ (run P j x).support) :
    ∃ w ∈ (run (image t 0) j (init x.mem)).support, v.pc = x.pc+w.pc ∧ v.mem = w.mem := by
  obtain ⟨z, _, _, alive, spans⟩ := path x rfl
  have law := (spans P live here _ le_rfl).run
  let z₀ := init x.mem
  obtain ⟨a, _, _, running, charge⟩ := path z₀ rfl
  have low := (charge (image t 0) rfl (At.self _) _ le_rfl).run
  induction j generalizing v with
  | zero =>
    obtain rfl : v = x := (PMF.mem_support_pure_iff _ _).mp hv
    exact ⟨z₀, (PMF.mem_support_pure_iff _ _).mpr rfl, rfl, rfl⟩
  | succ j ih =>
    rw [run_add] at hv ⊢
    obtain ⟨b, hb, hv⟩ := (PMF.mem_support_bind_iff _ _ _).mp hv
    obtain ⟨c,hc,pos,mem⟩ := ih (Nat.le_of_succ_le le) hb
    obtain ⟨i,hi,fetch⟩ := confined (x := z₀) (P := image t 0) path rfl rfl (At.self _) le hc
    have ok := List.all_eq_true.mp reg.plain i hi
    have ok' : ordinary (moveJump x.pc i) = true := by cases i <;> exact ok
    have top := ordinary_step ok' (live_prefix law (alive live) (Nat.le_of_succ_le le) hb)
      (at_shift reg here pos fetch)
    have base := ordinary_step ok (live_prefix low (running rfl) (Nat.le_of_succ_le le) hc) fetch
    rw [run_one, top] at hv
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hv
    refine ⟨deterministicState c i, (PMF.mem_support_bind_iff _ _ _).mpr ⟨c,hc,?_⟩,
      shifted_step pos mem⟩
    rw [run_one, base]
    simp

/-- Control addresses still contribute to time. The magnitude bound on
actual data operands needs only the memory high-water mark. -/
theorem Regular.operands (reg : Regular t) (path : Steps W t x.mem u k) (live : x.halted = false)
    (here : At P x.pc (image t x.pc)) :
    PrefixBounds P x k W.hi (W.env (lowered t).size).width := by
  let z := init x.mem
  obtain ⟨a, _, _, running, charge⟩ := path z rfl
  have low := charge (image t 0) rfl (At.self _) (lowered t).size (Nat.zero_add _).le
  intro j hj v hv _ i fetch
  obtain ⟨w,hw,pos,mem⟩ := replay reg path live here hj.le hv
  obtain ⟨b,_,hb⟩ := confined (x := z) (P := image t 0) path rfl rfl (At.self _) hj hw
  have safe := low.prefix j hj w hw (live_prefix low.run (running rfl) hj.le hw) b hb
  obtain rfl := Option.some.inj (fetch.symm.trans (at_shift reg here pos hb))
  rw [mem]
  cases b <;> exact safe

theorem operand_bound (path : Steps W text x.mem u k) (live : x.halted = false)
    (here : At P x.pc (code x.pc)) :
    PrefixBounds P x k W.hi (W.env 96).width :=
  regular.operands path live here

#print axioms code_shift
#print axioms operand_bound

end CVPRelease.GridRAM
