import ExactCVP.ReleaseLinkRateCopyCost

/-!
# Placed calls with an arbitrary continuation

The program depends on the placement and the guest text alone. The
mathematical trial budget appears only in the proof. The projection
retaining the guest's memory describes its law before the bank is erased.
-/

namespace CVPRelease.LinkRate

open LinftySVP.Algorithm Guest Simulation CVPRelease.Flow
open scoped ENNReal

/-- The caller can supply a prepared image or prepend the fixed copying loop. -/
def callCode (pc : ℕ) (G : Program) : Program :=
  Compile.program pc G ++ Clear.code (boundary pc G.length)

def program (pc : ℕ) (G : Program) : Program :=
  copyCode pc ++ callCode (pc+12) G

theorem callCode_length (pc : ℕ) (G : Program) :
    (callCode pc G).length = 16 * G.length + 11 := by
  rw [callCode, List.length_append, Compile.program_size, Clear.code_length]

theorem program_length (pc : ℕ) (G : Program) :
    (program pc G).length = 12 + (16 * G.length + 11) := by
  rw [program, List.length_append, copyCode_length, callCode_length]

theorem program_placed (pre G post : Program) :
    Placed (pre ++ program pre.length G ++ post) pre.length (program pre.length G) := by
  intro i hi
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right ..),
    Nat.add_sub_cancel_left, List.getElem?_append_left hi]

variable {H G : Program} {B pc T fee ret : ℕ} {s t : State} {x : List Bool} {xs : List ℕ}
    {total correct : Memory → Prop} {μ : PMF (Exit Mark)} {ν : PMF (Exit (Exit Mark))}

/-- The observed return is coupled to the final live state. Clock, peak,
cleanup and the guest's total postcondition hold on the entire support. -/
structure Outcome (H G : Program) (B ret : ℕ) (s : State) (x : List Bool)
    (T fee : ℕ) (total correct : Memory → Prop) (ν : PMF (Exit (Exit Mark))) : Prop where
  physical : Segment H s fee ν
  exactLaw : ν.map (result ∘ Exit.value) = execute G x (T+1)
  success : (2:ℝ≥0∞)/3 ≤ ν.toOuterMeasure {z | correct z.value.value.guest.mem}
  all : ∀ z ∈ ν.support,
    z.value.value.guest.halted = true ∧ z.value.value.guest.time ≤ T ∧
    z.value.value.guest.peak ≤ T ∧ total z.value.value.guest.mem ∧
    Cleared H B ret s z.value z.state ∧
    z.state.time ≤ s.time + fee ∧ z.state.peak ≤ s.peak + 2 * fee

theorem Outcome.mono {d : ℕ} (h : Outcome H G B ret s x T fee total correct ν)
    (le : fee ≤ d) : Outcome H G B ret s x T d total correct ν := by
  refine ⟨⟨fun z hz => (h.physical.bounded z hz).trans le, h.physical.physical,
    fun N hn => h.physical.resume N (le.trans hn)⟩, h.exactLaw, h.success, ?_⟩
  intro z hz
  obtain ⟨stop,time,peak,ok,cleanup,clock,space⟩ := h.all z hz
  exact ⟨stop,time,peak,ok,cleanup,by omega,by omega⟩

/-- The joint law after clearing still projects to the entire standalone
trial, including its erroneous outputs. -/
theorem call_placed (pl : Placed H pc (callCode pc G))
    (entry : Invoke.Entry B pc s x xs) (sol : Spec.Trial G x T total correct) :
    ∃ ν, Outcome H G B (boundary pc G.length) s x T (reserve B pc G.length T xs)
      total correct ν := by
  obtain ⟨μ, c, prob⟩ := Link.trial (Compile.placed_left pl) entry sol
  have tail := Compile.placed_right pl
  rw [← Control.return_pc] at tail
  obtain ⟨ν, finished⟩ := finish_contract c entry.high entry.well tail
  refine ⟨ν, finished.segment, ?_, ?_, ?_⟩
  · rw [← PMF.map_comp, finished.law, c.exactLaw]
  · rw [← finished.law, PMF.toOuterMeasure_map_apply] at prob
    exact prob
  · intro z hz
    obtain ⟨hy, clear, _, clock, space⟩ := finished.all z hz
    obtain ⟨_, _, halt, time, peak, ok, _⟩ := c.returned z.value hy
    exact ⟨halt,time,peak,ok,clear,clock,space⟩

theorem prepend_segment {α : Type} {q : PMF (Exit α)} {k d : ℕ}
    (path : run H k s = PMF.pure t) (bound : k ≤ d) (seg : Segment H t fee q) :
    Segment H s (d+fee) (q.map (Exit.after k)) := by
  constructor
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    exact Nat.add_le_add bound (seg.bounded y hy)
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    change y.state ∈ (run H (k+y.ticks) s).support
    rw [run_add, path, PMF.pure_bind]
    exact seg.physical y hy
  · intro N hN
    conv_lhs => rw [← Nat.add_sub_of_le (show k ≤ N by omega), run_add, path, PMF.pure_bind,
      seg.resume _ (by omega)]
    rw [PMF.bind_map]
    simp only [Function.comp_def, Exit.after, Nat.sub_sub]

/-- The entry clock and peak may already include any work by the caller. -/
theorem Outcome.prepend {k d : ℕ} (h : Outcome H G B ret t x T fee total correct ν)
    (well : WellFormed s) (path : run H k s = PMF.pure t) (bound : k ≤ d)
    (time : t.time ≤ s.time + d) (frame : Frame B s.mem t.mem) :
    Outcome H G B ret s x T (d+fee) total correct (ν.map (Exit.after k)) := by
  have seg := prepend_segment path bound h.physical
  refine ⟨seg, ?_, ?_, ?_⟩
  · rw [PMF.map_comp]
    exact h.exactLaw
  · rw [PMF.toOuterMeasure_map_apply]
    exact h.success
  · intro z hz
    have peak := peak_le_initial_plus_twice_elapsed _ _ _ _ well (seg.physical z hz)
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    obtain ⟨halt,gt,gp,ok,clear,clock,_⟩ := h.all y hy
    have c : Cleared H B ret s y.value y.state :=
      { clear with frame := frame.trans clear.frame }
    simp only [Exit.after] at peak ⊢
    exact ⟨halt,gt,gp,ok,c,by omega,by omega⟩

/-- Run the fixed physical text from a source buffer to a clean return.
The iteration count includes the header even when the input is empty. -/
theorem program_run {src : ℕ} (pl : Placed H pc (program pc G))
    (init : CopyInv B src x 0 (x.length+1) s.mem)
    (well : WellFormed s) (live : s.halted = false) (start : s.pc = pc)
    (sol : Spec.Trial G x T total correct) :
    ∃ ν, Outcome H G B (boundary (pc+12) G.length) s x T
      (totalFee B pc G.length x.length T) total correct ν := by
  obtain ⟨t, path, _, frame, entry⟩ :=
    run_copy init well live start (Compile.placed_left pl)
  have call := Compile.placed_right pl
  rw [copyCode_length] at call
  obtain ⟨ν, result⟩ := call_placed call entry sol
  have low := (init.source 0 (Nat.zero_le _)).1
  have pay := copyBill_le B src pc x (by omega)
  exact ⟨_, result.prepend well path.run_eq (copyTicks_le B pc x.length)
    (path.time.le.trans (Nat.add_le_add_left pay _)) frame⟩

theorem logBits_range_mono (B : ℕ) {j k : ℕ} (h : j ≤ k) :
    logBits B (List.range j) ≤ logBits B (List.range k) := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rw [List.range_succ, Heap.logBits_snoc]
    exact ih.trans (Nat.le_add_right ..)

theorem callFee_mono {l l' t t' : ℕ} (B pc size : ℕ) (hl : l ≤ l') (ht : t ≤ t') :
    callFee B pc size l t ≤ callFee B pc size l' t' := by
  have hc : capacity l t ≤ capacity l' t' :=
    Nat.add_le_add (Nat.succ_le_succ hl) (Nat.succ_le_succ ht)
  have ha : Invoke.allowance B pc size t (List.range (l+1)) ≤
      Invoke.allowance B pc size t' (List.range (l'+1)) := by
    simp only [Invoke.allowance, List.length_range]
    exact Nat.add_le_add (Nat.add_le_add (logBits_range_mono _ (Nat.succ_le_succ hl))
      (Nat.mul_le_mul_left _ ht)) (Nat.mul_le_mul (Nat.succ_le_succ ht) (price_mono _ _ _ hc))
  have hw : addressBits (capacity l t) ≤ addressBits (capacity l' t') := Nat.size_le_size hc
  simp only [callFee, reserve, eraseBound, List.length_range, Clear.scale]
  exact Nat.add_le_add ha (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.mul_le_mul (Nat.succ_le_succ hc) (Nat.add_le_add_right
      (Nat.add_le_add_left hw _) _)) ha))

theorem totalFee_mono {l l' t t' : ℕ} (B pc size : ℕ) (hl : l ≤ l') (ht : t ≤ t') :
    totalFee B pc size l t ≤ totalFee B pc size l' t' := by
  have hw : addressBits (l+1) ≤ addressBits (l'+1) := Nat.size_le_size (Nat.succ_le_succ hl)
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.succ_le_succ hl)
    (Nat.mul_le_mul_left 300 (Nat.add_le_add_right (Nat.add_le_add_left hw _) _)))
    (callFee_mono _ _ _ hl ht)

end CVPRelease.LinkRate
