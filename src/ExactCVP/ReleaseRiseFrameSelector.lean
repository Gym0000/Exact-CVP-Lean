import ExactCVP.ReleaseRiseFrameProjected

/-! # Realizing the final part of a worker with TabAllocate -/

namespace CVPRelease.RiseFrame

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_seq fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg)
open Spec (Coeff)
open FlagImage (Local Stage)

variable {F G R k w i j : ℕ} {m u v a b : Memory} {W : Window}
  {H : Program} {s t x y z : State} {xs : List (Coeff k)}
variable {slot : Slot} {n r budget : ℕ}
open CVPRelease.Flow (Exit Segment)

variable {p : PMF (List (Coeff k))} {μ : PMF (Exit (List (Coeff k)))}
open TabAllocate (Bases top output)
open TabSelect (Scalars answer Represents)
variable {L U h pc : ℕ} {D : Bases} {c : Scalars} {X : Split.IntTable h k}
  {target : Fin h → ℤ} {A : Spec.Basis h k} {T : Fin h → ℚ} {Q : ℚ}

theorem allocated (exec : TabAllocate.Execution H D c X target A T Q xs x y j)
    (lo : F+9 ≤ D.free) (high : 265 ≤ F) (clean : Guest.Clean D.free x.mem) :
    Kept F x.mem y.mem ∧
    Selected F (top D.free xs.length k) (output D.free xs.length k) (answer c A T Q xs) y.mem := by
  obtain ⟨_,_,eq⟩ := exec.returned
  have seen : y ∈ (run H j x).support := by rw [eq,PMF.mem_support_pure_iff]
  have fr := exec.saved j le_rfl _ seen
  have base : D.free ≤ output D.free xs.length k := by unfold output TabAllocate.dense; omega
  have grows : D.free ≤ top D.free xs.length k := base.trans (Nat.le_add_right ..)
  have size := TabSelect.answer_le c A T Q xs
  have rows : Rows (top D.free xs.length k) (output D.free xs.length k) (answer c A T Q xs) y.mem :=
    ⟨by omega,Nat.add_le_add_left (Nat.mul_le_mul_right k size) _,exec.value.cells⟩
  exact ⟨⟨fr.durable _ (by decide) (by decide),fun i l u => fr.before i l (by omega)⟩,
    rows,lo.trans grows,fun i hi => (fr.after i hi).trans (clean _ (grows.trans hi)),
    exec.value.free,exec.value.out,exec.value.count⟩

theorem allocation_width (sel : Selected F (top D.free xs.length k) (output D.free xs.length k)
    (answer c A T Q xs) b) (front : D.free ≤ L) (count : xs.length ≤ U) :
    outputWidth b ≤ addressBits (top L U k) := by
  have prod := Nat.mul_le_mul_right k count
  rw [sel.width]
  apply max_le
  · exact Nat.size_le_size (by unfold top output TabAllocate.dense; omega)
  · have := TabSelect.answer_le c A T Q xs
    exact Nat.size_le_size (by unfold top output TabAllocate.dense; omega)

/-- A positioned raw forest and the existing 461-instruction selector. -/
def selecting (raw : Slot) (pc : ℕ) : Program :=
  raw pc ++ TabAllocate.program (pc + (raw pc).length)

structure Raw (F L U w pc : ℕ) (a : Memory) (c : Scalars) (X : Split.IntTable h k)
    (target : Fin h → ℤ) (xs : List (Coeff k)) (x : State) : Prop where
  pc_eq : x.pc = pc
  live : x.halted = false
  kept : Kept F a x.mem
  count : xs.length ≤ U
  fit : TabSelect.Bounds c X target xs w
  data : ∃ D : Bases, F+9 ≤ D.free ∧ D.free ≤ L ∧ Guest.Clean D.free x.mem ∧
    TabAllocate.Below D h k xs.length ∧ TabAllocate.Input D c X target xs x.mem

theorem select_stage (high : 265 ≤ F) (rep : Represents c X target A T Q)
    (site : Guest.Placed H pc (TabAllocate.program pc))
    (mid : Stage H s budget p (Raw F L U w pc s.mem c X target) μ) :
    ∃ ν, Stage H s (budget + TabAllocate.timeBound L pc h k U w)
      (p.map (answer c A T Q)) (Bounded F (pc+461) (addressBits (top L U k)) s.mem) ν := by
  apply mid.next
  intro e _ raw
  obtain ⟨base,lo,front,clean,layout,input⟩ := raw.data
  have loc := site
  rw [← raw.pc_eq] at loc
  obtain ⟨z,j,exec⟩ := TabAllocate.placed layout input rep raw.live loc
  obtain ⟨kept,sel⟩ := allocated exec lo high clean
  have eTime := exec.within front raw.pc_eq.le raw.count raw.fit
  exact ⟨z,eTime,⟨exec.returned.1.trans (by rw [raw.pc_eq]),exec.returned.2.1,raw.kept.trans kept,
    _,_,sel⟩,allocation_width sel front raw.count⟩

/-- Only the production of the raw table remains a slot hypothesis.
The final allocation, selected table and copy widths are proved here. -/
theorem selecting_stage {raw : Slot} (h0 : Input F s.mem) (live : s.halted = false)
    (rep : Represents c X target A T Q)
    (site : Guest.Placed H s.pc (program (selecting raw) s.pc))
    (produce : ∀ x : State, x.pc = s.pc+31 → x.halted = false → Call F s.mem x.mem →
      Guest.Placed H x.pc (raw x.pc) →
      ∃ μ, Stage H x budget p (Raw F L U w (x.pc+(raw x.pc).length) x.mem c X target) μ) :
    let pc := s.pc+31+(raw (s.pc+31)).length
    let price := budget + TabAllocate.timeBound L pc h k U w
    let law := p.map (answer c A T Q)
    ∃ ν, Stage H s (timeBound F (savedWidth s.mem) (addressBits (top L U k)) price)
        law (Delivered H (selecting raw) F s) ν ∧
      ν.map (fun e => readback k e.state.mem) = law := by
  intro entry price law
  have worker : Worker H (selecting raw) F (addressBits (top L U k)) price s law := by
    intro x pos on call pl
    unfold selecting at pl
    obtain ⟨ν,step⟩ := produce x pos on call (Compile.placed_left pl)
    have chosen := select_stage h0.high rep (Compile.placed_right pl) step
    unfold selecting price entry
    rw [List.length_append,TabAllocate.program_length,← Nat.add_assoc x.pc,← pos]
    exact chosen
  obtain ⟨ν,step,read,_⟩ := stage h0 live site worker
  exact ⟨ν,step,read⟩

#print axioms selecting
#print axioms allocated
#print axioms allocation_width
#print axioms select_stage
#print axioms selecting_stage

end CVPRelease.RiseFrame
