import ExactCVP.ReleaseShearMatrixRAMRun

/-! # Magnitude of every changed word, including indirect transfers -/

namespace CVPRelease.ShearMatrixRAM

open CVP.BinaryFiber CVP.CircleKeys
open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun Observed Log)
open Chunks (Access Follows indirect blockLog)

open LinftySVP.Algorithm (Instr init bits_add_bound bits_sub_bound bits_mul_bound bits_emod_bound)
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open GaussRAM (PriceTrace)

variable {a : Request} {W : Window} {P : Program} {s z : State}
  {q : ℕ → State} {op : ℕ → Instr}

def FitsAccess (d : ℕ) : Option Access → Prop
  | none => True
  | some (.read _ v) | some (.write _ v) => bits v ≤ d

theorem idle_fits (d n : ℕ) : ∀ e ∈ idle n, FitsAccess d e := by
  intro e he
  have eq : e = none := (List.mem_replicate.mp he).2
  rw [eq]
  trivial

theorem loop_fits {d n : ℕ} {f : Fin n → Log} (each : ∀ i e, e ∈ f i → FitsAccess d e)
    (j : ℕ) (hj : j ≤ n) : ∀ e ∈ Edge.loopLog f j hj, FitsAccess d e := by
  induction j with
  | zero => exact idle_fits d 3
  | succ j ih =>
    intro e he
    rw [Edge.loopLog] at he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | h | (rfl|rfl) | h
    · trivial
    · exact each _ _ h
    · trivial
    · trivial
    · exact ih _ _ h

theorem scan_fits {d n : ℕ} {f : Fin n → Log} (each : ∀ i e, e ∈ f i → FitsAccess d e) :
    ∀ e ∈ scanLog f, FitsAccess d e := by
  intro e he
  rcases List.mem_append.mp he with h|h
  · exact idle_fits _ _ _ h
  · refine loop_fits (f := fun i => idle 1 ++ f i) ?_ _ le_rfl _ h
    intro i x hx
    exact (List.mem_append.mp hx).elim (idle_fits _ _ _) (each i x)

theorem schedule_fits (l : Layout a W) :
    ∀ e ∈ schedule a, FitsAccess (W.env 0).width e := by
  intro e he
  simp only [schedule, List.mem_append] at he
  rcases he with h|h|h|h
  · simp only [prepareLog,List.mem_append] at h
    rcases h with h|h|h|h
    · exact idle_fits _ _ _ h
    · exact idle_fits _ _ _ h
    · exact idle_fits _ _ _ h
    · exact loop_fits (f := fun _ : Fin a.exponent => idle 2)
        (fun _ => idle_fits _ _) _ le_rfl _ h
  · refine scan_fits (f := clearLog a) ?_ _ h
    intro i x hx
    simp only [clearLog, List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> first | trivial | exact Nat.zero_le _
  · refine scan_fits (f := diagLog a) ?_ _ h
    intro i x hx
    simp only [diagLog, List.mem_append] at hx
    rcases hx with h|h|h|h
    · exact idle_fits _ _ _ h
    · exact idle_fits _ _ _ h
    · exact idle_fits _ _ _ h
    · simp only [pairLog,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl <;> exact diag_bits l i
  · refine scan_fits (f := liftLog a) ?_ _ h
    intro i x hx
    simp only [liftLog,List.mem_append] at hx
    rcases hx with h|h|h
    · simp only [readLog,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl
      · trivial
      · change bits (Pilot.B.tag (a.tape i)) ≤ _
        cases a.tape i
        · exact l.one
        · change 2 ≤ _
          have := l.wide
          omega
      · trivial
    · exact idle_fits _ _ _ h
    · have wd : bits (a.digit i) ≤ (W.env 0).width := by
        rcases a.digit_bit i with eq|eq
        · rw [eq]; exact Nat.zero_le _
        · rw [eq]; exact l.one
      simp only [pairLog,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl <;> exact wd

theorem step_bound {m : Memory} {i : Instr} {cells d : ℕ}
    (bound : InstructionBounds cells d m i) (access : FitsAccess d (indirect m (some i)))
    (pc p : ℕ) : (i.exec pc m).2 p = m p ∨ bits ((i.exec pc m).2 p) ≤ 2*d+1 := by
  have upd (r : ℕ) (v : ℤ) (hv : bits v ≤ 2*d+1) :
      (m.update r v) p = m p ∨ bits ((m.update r v) p) ≤ 2*d+1 := by
    by_cases e : p = r
    · exact .inr (by simpa [e] using hv)
    · exact .inl (by simp [Finsupp.update_apply, e])
  cases i with
  | const r v => exact upd r v (bound.2.trans (by omega))
  | add r l b => exact upd r _ ((bits_add_bound _ _ bound.2.2.2.1 bound.2.2.2.2).trans (by omega))
  | sub r l b => exact upd r _ ((bits_sub_bound _ _ bound.2.2.2.1 bound.2.2.2.2).trans (by omega))
  | mul r l b => exact upd r _ ((bits_mul_bound _ _).trans
      ((Nat.add_le_add bound.2.2.2.1 bound.2.2.2.2).trans (by omega)))
  | ediv r l b =>
    have div : bits (m l / m b) ≤ bits (m l) := Nat.size_le_size (Int.natAbs_ediv_le_natAbs ..)
    exact upd r _ ((div.trans bound.2.2.2.1).trans (by omega))
  | emod r l b => exact upd r _ ((bits_emod_bound _ _).trans
      ((Nat.add_le_add bound.2.2.2.1 bound.2.2.2.2).trans (by omega)))
  | load r b =>
    change bits (m (m b).toNat) ≤ d at access
    exact upd r _ (access.trans (by omega))
  | store b r =>
    change bits (m r) ≤ d at access
    exact upd _ _ (access.trans (by omega))
  | jmpPos | randBit | halt => exact .inl rfl

theorem local_operands (l : Layout a W) (live : s.halted = false)
    (path : Steps W text s.mem z.mem (ticks a)) (codeAt : At P s.pc (code s.pc))
    (tr : PriceTrace P s z (ticks a) q op) :
    ∀ j < ticks a, InstructionBounds W.hi (W.env 0).width (q j).mem (op j) := by
  obtain ⟨y,_,_,_,exec⟩ := path (init s.mem) rfl
  have sp := exec (CenterRAM.image text) rfl (At.self _) 73 (by rw [text_size]; exact le_rfl)
  obtain ⟨v,ins,ref⟩ := WeighAll.trace_of_steps (s := init s.mem) clean path rfl
    (At.self _) sp.run
  have env : W.env 73 = W.env 0 := by
    have := l.room
    simp only [Window.env,max_eq_left (show 73 ≤ W.hi by omega),Nat.max_zero]
  unfold code at codeAt
  rw [CenterRAM.image_at] at codeAt
  obtain ⟨same,placed⟩ := ShearRAM.align codeAt ref tr ⟨rfl,rfl,rfl,live⟩
  intro j hj
  have running : (v j).halted = false := by
    cases j with
    | zero => rw [ref.start]; rfl
    | succ j => rw [ref.next j (by omega)]; rfl
  have h := sp.prefix j hj _ (ref.support hj.le) running _ (ref.fetch j hj)
  rw [env] at h
  rw [(same j hj.le).mem,placed j hj]
  exact GaussRAM.bounds_relocate _ h

theorem data_bound (l : Layout a W) (live : s.halted = false)
    (path : Trace W text s.mem z.mem (ticks a) (writes a) (schedule a) (rounds a))
    (codeAt : At P s.pc (code s.pc)) (tr : PriceTrace P s z (ticks a) q op) :
    ShearRAM.DataBound W P s (ticks a) := by
  have small := local_operands l live path.steps codeAt tr
  have log := path.observed P s rfl live codeAt
  constructor
  · intro j hj v hv _ i fetch
    rw [tr.path j hj.le] at hv
    obtain rfl : v = q j := (PMF.mem_support_pure_iff _ _).mp hv
    obtain rfl := Option.some.inj (fetch.symm.trans (tr.fetch j hj))
    exact small j hj
  · intro j hj v hv p
    rw [tr.path j hj] at hv
    obtain rfl : v = q j := (PMF.mem_support_pure_iff _ _).mp hv
    induction j with
    | zero => rw [tr.start]; exact .inl rfl
    | succ j ih =>
      have seen := log j (by rw [path.length]; exact hj) _ (tr.support (by omega))
      rw [tr.fetch j hj] at seen
      have fit := schedule_fits l _ (List.getElem_mem (show j < (schedule a).length by rw [path.length]; exact hj))
      rw [← seen] at fit
      rw [tr.next j hj]
      change ((op j).exec (q j).pc (q j).mem).2 p = _ ∨
        bits (((op j).exec (q j).pc (q j).mem).2 p) ≤ _
      rcases step_bound (small j hj) fit (q j).pc p with same | wd
      · rw [same]; exact ih (by omega) ((PMF.mem_support_pure_iff _ _).mpr rfl)
      · exact .inr wd


end CVPRelease.ShearMatrixRAM

