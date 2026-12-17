import ExactCVP.ReleaseBackRAMSchedule

/-! # Indirect operands at every physical prefix -/

namespace CVPRelease.BackRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table Vec Small)
open Chunks (indirect)
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits, State → MachineState,
  Program → Code, run → execute

variable {W : Window} {s y : Mem} {p : Ports} {n k w : ℕ}
  {A : Table n} {b o v : Vec n}

/-- Each transfer involving the output uses zero or a final solution
word. These bounds are independent of the old contents. -/
def OutputWord (p : Ports) (k w : ℕ) (v : Vec n) (a : ℕ) (x : ℤ) : Prop :=
  wordBits x ≤ k * Backsolve.step n w ∧
  ∃ i : Fin n, a = p.out+i.val ∧ (x = 0 ∨ (i.val < k ∧ x = v i))

def Source (p : Ports) (n a : ℕ) : Prop :=
  a ∈ rg p.matrix (n*n) ∨ (∃ i : Fin n, a = p.target+i.val*p.stride) ∨
    (p.shifted = true ∧ a ∈ rg p.off n)

def Allowed (W : Window) (s : Mem) (p : Ports) (k w : ℕ) (v : Vec n) :
    Option Chunks.Access → Prop
  | none => True
  | some (.read a x) =>
    256 < a ∧ a < W.hi ∧
    ((Source p n a ∧ a ∉ rg p.out n ∧ s a = x ∧ wordBits x ≤ w) ∨ OutputWord p k w v a x)
  | some (.write a x) => 256 < a ∧ a < W.hi ∧ OutputWord p k w v a x

theorem zero_word (p : Ports) (k w : ℕ) (v : Vec n) (i : Fin n) :
    OutputWord p k w v (p.out+i.val) 0 :=
  ⟨Nat.zero_le _, i, rfl, .inl rfl⟩

theorem current_word (p : Ports) (hk : k ≤ n) (small : Small w A b o) (j : ℕ) (i : Fin n) :
    OutputWord p k w (Backsolve.solve A b o k) (p.out+i.val)
      (current (Backsolve.solve A b o k) j i) := by
  rw [current]
  split
  · by_cases lt : i.val < k
    · exact ⟨Backsolve.solve_bound small hk i, i, rfl, .inr ⟨lt, rfl⟩⟩
    · have eq : Backsolve.solve A b o k i = 0 :=
        Backsolve.fixed A b o (fun _ => 0) i (le_of_not_gt lt)
      rw [eq]
      exact zero_word ..
  · exact zero_word ..

theorem backLog_allowed (l : Layout W p n) (hk : k ≤ n) (h : Input p k A b o s)
    (small : Small w A b o) :
    ∀ a ∈ backLog p A b o hk, Allowed W s p k w (Backsolve.solve A b o k) a := by
  let ok := Allowed W s p k w (Backsolve.solve A b o k)
  have no : ok none := trivial
  have mx (i j : Fin n) : ok (some (.read (p.matrix+i.val*n+j.val) (A i j))) := by
    obtain ⟨lo, hi⟩ := ((l.row i).addresses j).1
    have mem := Edge.row_mem p.matrix i j
    exact ⟨lo, hi, .inl ⟨.inl mem, Finset.disjoint_left.mp l.matrixFree mem,
      h.matrix i j, small.matrix i j⟩⟩
  change ∀ a ∈ _, ok a
  rw [backLog, List.forall_mem_append, clearLog, List.forall_mem_append, reverseLog,
    List.forall_mem_append]
  refine ⟨⟨by simp [no], Edge.loopLog_all no ?_ _ _⟩, by simp [no], Edge.loopLog_all no ?_ _ _⟩
  · intro i
    obtain ⟨lo, hi⟩ := ((l.row i).addresses i).2
    have put : ok (some (.write (p.out+i.val) 0)) := ⟨lo, hi, zero_word ..⟩
    simp [putLog, no, put]
  · intro j
    let i := j.castLE hk
    let answer := Backsolve.solve A b o k
    change ∀ a ∈ rowLog p A b o (current answer (i.val+1)) i (answer i), ok a
    rw [rowLog, List.forall_mem_append, List.forall_mem_append, valueLog,
      List.forall_mem_append, List.forall_mem_append, List.forall_mem_append,
      ScoreRAM.dotLog, List.forall_mem_append]
    obtain ⟨lo, hi⟩ := ((l.row i).addresses i).2
    have put : ok (some (.write (p.out+i.val) (answer i))) :=
      ⟨lo, hi, Backsolve.solve_bound small hk i, i, rfl, .inr ⟨j.isLt, rfl⟩⟩
    refine ⟨by simp [no], ⟨⟨⟨by simp [no], Edge.loopLog_all no ?_ _ _⟩, ?_⟩,
      ?_, by simp [no]⟩, by simp [putLog, no, put]⟩
    · intro r
      obtain ⟨rl, rh⟩ := ((l.row i).addresses r).2
      have read : ok (some (.read (p.out+r.val) (current answer (i.val+1) r))) :=
        ⟨rl, rh, .inr (current_word p hk small _ r)⟩
      simp [ScoreRAM.termLog, no, mx i r, read]
    · obtain ⟨tl, th, sep⟩ := l.targetOK i
      have target : ok (some (.read (p.target+i.val*p.stride) (b i))) :=
        ⟨tl, th, .inl ⟨.inr (.inl ⟨i, rfl⟩), sep, h.target i, small.target i⟩⟩
      simp [readLog, no, mx i i, target]
    · by_cases on : p.shifted = true
      · obtain ⟨ol, oh, sep⟩ := l.offsetOK on
        have mem : p.off+i.val ∈ rg p.off n := mem_rg.mpr ⟨Nat.le_add_right .., by omega⟩
        have val := h.shift i
        rw [ite_eq_left on] at val
        have shift : ok (some (.read (p.off+i.val) (o i))) :=
          ⟨by omega, by omega, .inl ⟨.inr (.inr ⟨on, mem⟩), Finset.disjoint_left.mp sep mem,
            val, small.shift i⟩⟩
        simp [shiftLog, no, on, shift]
      · simp [shiftLog, no, on]

theorem back_indirect_safe {P : Code} {x : MachineState}
    (l : Layout W p n) (hk : k ≤ n) (h : Input p k A b o x.mem)
    (small : Small w A b o) (wide : width n w p.stride ≤ (W.env 0).width)
    (live : x.halted = false) (code : At P x.pc (backProgram x.pc)) :
    ∀ j < backTicks n k, ∀ y ∈ (execute P j x).support,
      Allowed W x.mem p k w (Backsolve.solve A b o k) (indirect y.mem P[y.pc]?) := by
  obtain ⟨_, path, _⟩ := back_exact l hk h small wide
  intro j hj y hy
  have lt := hj.trans_eq path.length.symm
  rw [path.accesses P x rfl live code j lt y hy]
  exact backLog_allowed l hk h small _ (List.getElem_mem lt)

#print axioms back_indirect_safe

end CVPRelease.BackRAM
