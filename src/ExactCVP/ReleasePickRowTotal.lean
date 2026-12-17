import ExactCVP.ReleasePickTicket
import ExactCVP.ReleaseReverseRAM
import ExactCVP.ReleaseWeighAll

/-! The two physical slices and the cumulative sum retained by the actual picker. -/

namespace CVPRelease.PickRow

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {m u : Memory} {W : Window} {src a b n base r k : ℕ}

/-- The two lists and both physical intervals belong to the very same tape. -/
structure Slice (m : Memory) (src : ℕ) (x : Scalar.Tape (a+b)) : Prop where
  front : Pilot.B.Tagged m src (List.ofFn (Scalar.front a b x))
  back : Pilot.B.Tagged m (src+a) (List.ofFn (Scalar.back a b x))
  take : (List.ofFn x).take a = List.ofFn (Scalar.front a b x)
  drop : (List.ofFn x).drop a = List.ofFn (Scalar.back a b x)

theorem slice_iff (x : Scalar.Tape (a+b)) :
    Slice m src x ↔ Pilot.B.Tagged m src (List.ofFn x) := by
  constructor
  · intro s
    apply Draw.tagged_ofFn_iff.mpr
    intro i
    cases i using Fin.addCases with
    | left j => exact Draw.tagged_ofFn_iff.mp s.front j
    | right j =>
      have h := Draw.tagged_ofFn_iff.mp s.back j
      rw [Nat.add_assoc] at h
      exact h
  · intro h
    obtain ⟨f,g⟩ := Roll.tagged_split h
    refine ⟨f,g,?_,?_⟩
    · apply List.ext_getElem
      · simp
      · intro i hi hj
        simp [Scalar.front]
    · apply List.ext_getElem
      · simp
      · intro i hi hj
        simp [Scalar.back]

/-- Check the destinations in the finite loop body, including its compiled jumps.
Indirect stores would invalidate this check regardless of their current pointer. -/
def avoidsTotal : Instr → Bool
  | .store .. => false
  | .const d _ | .add d _ _ | .sub d _ _ | .mul d _ _ | .ediv d _ _ | .emod d _ _
    | .load d _ | .randBit d => d != 204
  | .jmpPos .. | .halt => true

theorem attempts_checked :
    (fragment ctl (lowered PickTicket.attempts) 0).all avoidsTotal = true := rfl

/-- Register 204 survives both the accepting search and all the rejections.
Use a placement at zero only to read off the destination of each fetched opcode.
The memory endpoint of Steps is common to all placements. -/
theorem attempts_total {reads : Ticket.Reads}
    (path : Ticket.Path W PickTicket.writes PickTicket.attempts m u k reads) :
    u 204 = m 204 := by
  let s : State := ⟨0,m,false,0,0⟩
  let P := fragment ctl (lowered PickTicket.attempts) 0
  have atZero : At P s.pc (fragment ctl (lowered PickTicket.attempts) s.pc) := At.self _
  obtain ⟨z, mem, _, _, all⟩ := path.steps s rfl
  have ret := (all P rfl atZero _ le_rfl).run
  have wr : WritePrefix P s k (PickTicket.writes.erase 204) := by
    have orig := path.prefixIn P s rfl rfl atZero
    intro j hj v hv live i code l hl
    refine Finset.mem_erase.mpr ⟨?_, orig j hj v hv live i code l hl⟩
    have ok := List.all_eq_true.mp attempts_checked i (List.mem_of_getElem? code)
    rintro rfl
    cases i <;> simp [avoidsTotal, writeTarget] at hl ok <;> contradiction
  have h := wr.frame k le_rfl z (by rw [ret]; simp) 204 (by simp)
  rwa [mem] at h

open Weights.Pure (total)

/-- Strengthen the public result of pickText using its actual preparation
and attempt traces. In particular no total or ticket width is an ABI input. -/
theorem pick_total {A : Fin n → ℕ} {i₀ : Fin n} {x : Weights.FlatTape (total A) r}
    (pos : 0 < total A) (bnd : PickTicket.Bounds W base n src r (total A))
    (e : PickTicket.Entry m base src A i₀ x) :
    ∃ z, Ticket.Path W PickTicket.writes PickTicket.pickText m z (PickTicket.ticks A x)
      (PickTicket.reads base src A x) ∧ PickTicket.Result base src A i₀ x z ∧
      z 204 = (total A : ℤ) := by
  obtain ⟨v, f, ready⟩ := PickTicket.prepare_path pos bnd e
  obtain ⟨z, g, out⟩ := PickTicket.attempts_path pos bnd ready
  exact ⟨z, f.seq g, ⟨e.frame bnd (f.frame.trans g.frame), out.row, out.flag⟩,
    (attempts_total g).trans ready.total⟩

end CVPRelease.PickRow
