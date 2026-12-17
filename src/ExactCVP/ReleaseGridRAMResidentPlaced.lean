import ExactCVP.ReleaseGridRAMResident

/-! # Physical placement of the single-pointer entry -/

namespace CVPRelease.GridRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open Edge (ExactRun Observed Log)
open Grid (entryBits)

variable {W : Window} {P : Program} {x y z v : State} {s u : Memory}
  {m n g p d l k j : ℕ} {A : Basis m n} {log : Log}

open LinftySVP.Algorithm (space run_one)

theorem resident_small (A : Basis m n) (p : ℕ) :
    ∀ e ∈ residentSchedule A p, transferFits (wordBound m n (entryBits A)) e := by
  rw [residentSchedule, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_cons]
  exact ⟨⟨(Setup.size_self m).trans (by unfold wordBound; omega),
    (Setup.size_self n).trans (by unfold wordBound; omega), by simp⟩, schedule_bound _ _ A⟩

theorem resident_card (m n g p : ℕ) (src : 257 < p) :
    (residentWrites m n g p).card ≤ 2*count m n g+24 := by
  apply (Finset.card_union_le ..).trans
  rw [writes_card (d := dest m n p) (by unfold dest; omega),
    show descriptorWrites.card = 5 by decide]
  omega

def residentSpace (hi b l : ℕ) :=
  (2*l+24) * (DenomRAM.addrLen hi + tempBits hi b + 1)

theorem resident_peak (src : 257 < p) (top : dest m n p + 2*count m n g ≤ W.hi)
    (frame : WritePrefix P x k (residentWrites m n g p))
    (words : WriteBound P x k (tempBits W.hi W.width))
    (le : j ≤ k) (hv : v ∈ (run P j x).support) :
    v.peak ≤ max x.peak (space x.mem + residentSpace W.hi W.width (count m n g)) := by
  have cap : ∀ a ∈ residentWrites m n g p, a ≤ W.hi := by
    intro a ha
    have : p ≤ dest m n p := by unfold dest; omega
    simp only [residentWrites, descriptorWrites, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, mem_writes] at ha
    omega
  induction j generalizing v with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hv
    exact le_max_left ..
  | succ j ih =>
    have sp := DenomRAM.space_frame (frame.frame _ le _ hv) cap (words.changed le hv)
    have spaceBound : space v.mem ≤ space x.mem + residentSpace W.hi W.width (count m n g) := by
      rw [residentSpace, DenomRAM.addrLen_eq]
      exact sp.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (resident_card m n g p src)) _)
    rw [run_add] at hv
    obtain ⟨w,hw,hv⟩ := (PMF.mem_support_bind_iff _ _ _).mp hv
    rw [run_one] at hv
    exact (DenomRAM.step_peak hv).trans
      (max_le (ih (Nat.le_of_succ_le le) hw) (spaceBound.trans (le_max_right ..)))

/-- The first two indirect reads obtain m and n. The remaining transfers
are those of the 96-instruction kernel. The array can start at 258. -/
theorem resident_placed (src : 257 < p) (base : x.mem 209 = (p : ℤ))
    (data : WordsAt x.mem p (Spec.basisFields A)) (live : x.halted = false)
    (here : At P x.pc (residentCode x.pc)) :
    let g := entryBits A
    let B := residentWindow m n g p
    let E := residentWrites m n g p
    ∃ log : Log, ∃ z, log.length ≤ 8 + ticks m n g ∧
      run P log.length x = PMF.pure z ∧ z.pc = x.pc + 104 ∧ z.halted = false ∧
      Result A (p+2) (dest m n p) z.mem ∧ WordsAt z.mem p (Spec.basisFields A) ∧
      z.mem 209 = (p:ℤ) ∧ SameOutside E x.mem z.mem ∧ PrefixIn residentText x.mem log.length E ∧
      WritePrefix P x log.length E ∧ Chunks.Follows P x log ∧
      log.filterMap id = residentSchedule A p ∧
      PrefixBounds P x log.length B.hi (operandBits B.hi B.width) ∧
      WriteBound P x log.length (tempBits B.hi B.width) ∧
      z.time ≤ x.time + charge B.hi (x.pc+104) B.width (8+ticks m n g) ∧
      z.peak ≤ max x.peak (space x.mem + residentSpace B.hi B.width (count m n g)) ∧
      (∀ j ≤ log.length, ∀ v ∈ (run P j x).support,
        SameOutside E x.mem v.mem ∧ WordsAt v.mem p (Spec.basisFields A)) ∧
      ∀ fuel, run P (log.length+fuel) x = run P fuel z := by
  intro g B E
  obtain ⟨u, log, path, bound, ⟨out, kept, ptr⟩, obs, eq⟩ := resident_traffic src base data
  obtain ⟨z, hz, pc, running, spans⟩ := path.steps x rfl
  have span := spans P live here (x.pc+104) (by rw [resident_size])
  have pre := path.writes P x rfl live here
  have trace := obs P x rfl live here
  have top : dest m n p + 2*count m n g ≤ B.hi := le_max_right ..
  have room : 104 ≤ B.hi := by unfold dest at top; omega
  have width : (B.env (lowered residentText).size).width = operandBits B.hi B.width := by
    rw [resident_size, Window.env, max_eq_left room, operandBits, DenomRAM.addrLen_eq]
  have safe : PrefixBounds P x log.length B.hi (operandBits B.hi B.width) := by
    rw [← width]
    exact resident_regular.operands path.steps live here
  have small : WriteBound P x log.length (tempBits B.hi B.width) := by
    rw [tempBits, ← width]
    refine resident_regular.write_bound path.steps live here trace ?_
    rw [eq, width]
    intro e he
    have fit : wordBound m n g ≤ operandBits B.hi B.width :=
      show B.width ≤ _ by unfold operandBits; omega
    have h := resident_small A p e he
    cases e <;> exact Nat.le_trans h fit
  have mem : z ∈ (run P log.length x).support := by rw [span.run]; simp
  subst u
  refine ⟨log,z,bound,span.run,pc,running live,out,kept,ptr,path.frame,path.writes,pre,trace,
    eq,safe,small,?_,resident_peak src top pre small le_rfl mem,?_,?_⟩
  · rw [← charge_eq]
    exact span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _)
  · intro j hj v hv
    have fr := pre.frame j hj v hv
    exact ⟨fr, resident_keep src data fr⟩
  · intro fuel
    rw [run_add, span.run, PMF.pure_bind]

#print axioms residentSpace
#print axioms residentSchedule
#print axioms resident_placed

end CVPRelease.GridRAM
