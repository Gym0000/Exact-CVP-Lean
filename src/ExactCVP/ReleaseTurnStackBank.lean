import ExactCVP.ReleaseTurnStackFork

/-! # The fixed outer-trial bank and an extended subcall bank -/

namespace CVPRelease.TurnStack

open LinftySVP.Algorithm (Program State Memory run run_add bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg Checked)

open CVPRelease.Flow (Exit Segment)
open FlagImage (Stage)
open Spec (Coeff)
open OrientFork (Resident)

open scoped RSA.Machine.Primitives

/-- All 42 mandatory words in increasing order. -/
def outer : List Reg :=
  [r[105], r[115], r[119], r[120], r[121], r[122], r[123], r[124], r[125], r[126], r[127],
   r[131], r[132], r[150], r[151], r[152], r[153], r[154], r[155], r[156], r[157],
   r[165], r[166], r[167], r[168], r[169], r[170], r[171], r[209], r[220], r[221],
   r[222], r[223], r[224], r[231], r[239], r[240], r[241], r[242], r[243], r[244], r[245]]

/-- The extra 38 words follow the same outer prefix. -/
def extended : List Reg :=
  outer ++ [r[140], r[141], r[142], r[143], r[144], r[145], r[146], r[147], r[148], r[149],
    r[172], r[173], r[174], r[175], r[176], r[177], r[178], r[179], r[180], r[181], r[182],
    r[183], r[184], r[185], r[186], r[187], r[188], r[189], r[190], r[191], r[192], r[193],
    r[194], r[195], r[196], r[197], r[198], r[199]]

/-- A Boolean certificate keeps distinctness checks local to a single list head. -/
def legal : List Reg → Bool
  | [] => true
  | r :: rs => decide (r.val ≠ 212 ∧ (r.val < 20 ∨ 22 < r.val) ∧ r.val ≠ 217 ∧ r.val ≠ 225)
    && !rs.contains r && legal rs

theorem legal_valid {rs : List Reg} (h : legal rs = true) : Valid rs := by
  induction rs with
  | nil => simp [Valid, Spill.Valid]
  | cons r rs ih =>
    simp only [legal, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨a, b, c⟩, d⟩, e⟩ := h
    have ok := ih e
    have fresh : r ∉ rs := fun m => Bool.noConfusion (d.symm.trans (List.contains_iff_mem.mpr m))
    refine ⟨⟨List.nodup_cons.mpr ⟨fresh, ok.1.1⟩, ?_⟩, ?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | m
      · exact ⟨a, b⟩
      · exact ok.1.2 i m
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | m
      · exact c
      · exact ok.2 i m

theorem outer_valid : Valid outer := legal_valid (by decide)
theorem extended_valid : Valid extended := legal_valid (by decide)

def outerPush := push outer
def outerPop := pop outer
def outerCall := call outer
def outerFork := fork outer

theorem counts : outer.length = 42 ∧ extended.length = 80 ∧ ticks outer = 134 ∧
    ticks extended = 248 := by decide

theorem outer_lengths (body : Text) :
    (lowered outerPush).size = 134 ∧ (lowered outerPop).size = 134 ∧
    (lowered (outerCall body)).size = 268 + (lowered body).size ∧
    (lowered (outerFork body)).size = 583 + (lowered body).size := by
  rw [outerPush, push, size, push_length, outerPop, pop, size, pop_length, outerCall,
    call_size, outerFork, fork_size, counts.2.2.1]
  omega

variable {F n B i : ℕ} {m a v : Memory} {s z : State} {P : Program} {body : Text}
    {p : PMF (Coeff n)} {x : Coeff n}

theorem Resumed.reg (h : Resumed F outer m x v) (hi : i ∈ outer.map Fin.val) :
    v i = m i := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hi
  exact h.bank r hr

theorem outer_push (h : Entry F s.mem) (live : s.halted = false)
    (here : At P s.pc (code outerPush s.pc)) :
    ∃ a, Paid P (pushOps outer) (F+43) (width outer s.mem) (pushWrites F outer) s a ∧
      Pushed F outer s.mem a.mem ∧ Entry (F+43) a.mem ∧ a.pc = s.pc+134 := by
  unfold code outerPush push at here
  rw [fixed] at here
  obtain ⟨a, pre, result⟩ := push_placed outer_valid h.high h.cursor live here
  exact ⟨a, pre, result, result.entry h.clean, by rw [pre.next, push_length, counts.2.2.1]⟩

theorem outer_pop (h : Pushed F outer m a) (g : Returned (F+43) a x z.mem)
    (live : z.halted = false) (here : At P z.pc (code outerPop z.pc)) :
    ∃ t, Paid P (popOps outer) (F+43) (max (width outer m) (bits (z.mem 225)))
      (popWrites outer) z t ∧ Popped outer m z.mem t.mem ∧ Resumed F outer m x t.mem ∧
      t.pc = z.pc+134 := by
  unfold code outerPop pop at here
  rw [fixed] at here
  obtain ⟨t, paid, out, back⟩ := pop_placed outer_valid h g live here
  exact ⟨t, paid, out, back, by rw [paid.next, pop_length, counts.2.2.1]⟩

theorem outer_stage (entry : Entry F s.mem) (live : s.halted = false)
    (here : At P s.pc (code (outerCall body) s.pc))
    (middle : ∀ a : State, a.halted = false → a.pc = s.pc+134 → Pushed F outer s.mem a.mem →
      Entry (F+43) a.mem → At P a.pc (code body a.pc) →
      ∃ μ, Stage P a B p (Ends body a (F+43)) μ) :
    ∃ a μ ν, CallRun P outer body s F p a B μ ν ∧
      ν.map (fun e => OrientFork.read n e.state.mem) = p := by
  obtain ⟨a, μ, ν, path⟩ := call_stage (p := p) (B := B) outer_valid entry live here
    (fun a pre => middle a pre.live (by rw [pre.next, push_length, counts.2.2.1]))
  exact ⟨a, μ, ν, path, read_law path.stage⟩

#print axioms outer
#print axioms extended
#print axioms outerPush
#print axioms outerPop
#print axioms outerCall
#print axioms outerFork
#print axioms outer_valid
#print axioms extended_valid
#print axioms outer_push
#print axioms outer_pop
#print axioms outer_stage

end CVPRelease.TurnStack
