import ExactCVP.ReleaseTinyScanTransfers

/-! # Every indirect read and write in the caller -/

namespace CVPRelease.TinyScan

open LinftySVP.Algorithm (Memory bits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table Vec digits solve)
open Tiny (leafCount)
open ScoreRAM (Traced)
open Edge (RowAt TableAt ExactRun Observed Log)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)

variable {W : Window} {p : Ports} {n w a j L : ℕ} {C : Table n} {b : Vec n}
  {P : Program} {s z : State}

open Chunks (Access indirect)

/-- A changing high word belongs either to the offset vector or to the
current row. The latter is first cleared and then filled in reverse order. -/
def Dynamic (p : Ports) (C : Table n) (b : Vec n) (a x : ℕ) (v : ℤ) : Prop :=
  ∃ i : Fin n, (x = p.free+i.val ∧ v = digits n a i) ∨
    (x = cursor p n a+i.val ∧ (v = 0 ∨ v = candidate C b a i))

def Original (p : Ports) (n : ℕ) (s : Memory) (x : ℕ) (v : ℤ) : Prop :=
  (x ∈ rg p.matrix (n*n) ∨ x ∈ rg p.target n) ∧ s x = v

def transferWidth (n w : ℕ) := payload n w + n * Backsolve.step n (payload n w)

def Allowed (p : Ports) (w : ℕ) (C : Table n) (b : Vec n) (s : Memory) : Option Access → Prop
  | none => True
  | some (.read x v) =>
    256 < x ∧ x < stop p n ∧ bits v ≤ transferWidth n w ∧
    (Original p n s x v ∨ ∃ a < leafCount n, Dynamic p C b a x v)
  | some (.write x v) =>
    p.free ≤ x ∧ x < stop p n ∧ bits v ≤ transferWidth n w ∧
    ∃ a < leafCount n, Dynamic p C b a x v

variable {d u r y : State} {x : ℕ} {v : ℤ}

theorem output_word (ha : a < leafCount n)
    (o : BackRAM.OutputWord (ports p n a) n (payload n w) (candidate C b a) x v) :
    p.free ≤ x ∧ x < stop p n ∧ bits v ≤ transferWidth n w ∧
    ∃ a < leafCount n, Dynamic p C b a x v := by
  obtain ⟨bound, i, rfl, val⟩ := o
  have lo : p.free + n ≤ cursor p n a := cursor_low ..
  have hi : cursor p n a + n ≤ stop p n := by
    rw [← cursor_step]
    exact cursor_mono p n ha
  change p.free ≤ cursor p n a + i.val ∧ cursor p n a + i.val < stop p n ∧ _
  exact ⟨by omega, by omega, bound.trans (Nat.le_add_left ..), a, ha, i, .inr
    ⟨rfl, val.imp_right fun pair => pair.2⟩⟩

theorem Calls.source (c : Calls p w C b a P s d u r y)
    (h : Input p C b s.mem) (ha : a < leafCount n)
    (src : BackRAM.Source (ports p n a) n x) (eq : r.mem x = v) :
    Original p n s.mem x v ∨ ∃ a < leafCount n, Dynamic p C b a x v := by
  rcases src with mat | ⟨i, rfl⟩ | ⟨_, off⟩
  · change x ∈ rg p.matrix (n*n) at mat
    have xm := mem_rg.mp mat
    let i : Fin (n*n) := ⟨x-p.matrix, by omega⟩
    have left := Edge.tableAt_iff_flat.mp h.matrix i
    have right := Edge.tableAt_iff_flat.mp c.solveArgs.matrix i
    have e : p.matrix+i.val = x := Nat.add_sub_of_le xm.1
    have same : s.mem (p.matrix+i.val) = r.mem (p.matrix+i.val) := left.trans right.symm
    rw [e] at same
    exact .inl ⟨.inl mat, same.trans eq⟩
  · have tv := c.solveArgs.target i
    simp only [ports, Nat.mul_one] at tv eq ⊢
    exact .inl ⟨.inr (mem_rg.mpr ⟨Nat.le_add_right .., by omega⟩),
      (h.target i).trans (tv.symm.trans eq)⟩
  · change x ∈ rg p.free n at off
    rw [mem_rg] at off
    let i : Fin n := ⟨x-p.free, by omega⟩
    have e : p.free+i.val = x := Nat.add_sub_of_le off.1
    have val : r.mem (p.free+i.val) = digits n a i := c.solveArgs.shift i
    rw [e] at val
    exact .inr ⟨a, ha, i, .inl ⟨e.symm, eq.symm.trans val⟩⟩

theorem Calls.back_allowed (c : Calls p w C b a P s d u r y) (l : Separate p n)
    (h : Input p C b s.mem) (f : Fits w C b) (ha : a < leafCount n) :
    ∀ e ∈ BackRAM.backLog (ports p n a) C b (digits n a) le_rfl, Allowed p w C b s.mem e := by
  intro e he
  have g := BackRAM.backLog_allowed ((concrete l w).back ha) le_rfl c.solveArgs (f.small a) e he
  rcases e with _ | (⟨x,v⟩ | ⟨x,v⟩)
  · trivial
  · obtain ⟨lo,hi,src⟩ := g
    refine ⟨lo, hi, ?_⟩
    rcases src with ⟨src, _, eq, bound⟩ | row
    · exact ⟨bound.trans (Nat.le_add_right ..), c.source h ha src eq⟩
    · have out := output_word (C := C) (b := b) ha row
      exact ⟨out.2.2.1, .inr out.2.2.2⟩
  · exact output_word ha g.2.2

theorem log_allowed (l : Layout W p n) (h : Input p C b s.mem) (f : Fits w C b)
    (wide : width n w ≤ (W.env 0).width) (live : s.halted = false)
    (code : At P s.pc (program s.pc)) :
    ∀ e ∈ accessLog p C b, Allowed p w C b s.mem e := by
  have no : Allowed p w C b s.mem none := trivial
  rw [accessLog, List.forall_mem_append, List.forall_mem_append]
  refine ⟨⟨by simp [no], Edge.loopLog_all no ?_ _ _⟩, by simp [no]⟩
  intro i
  obtain ⟨d,u,r,y,c⟩ := calls_at l h f wide live code i.rev.isLt
  rw [passLog, bodyLog, List.forall_mem_append, List.forall_mem_append,
    List.forall_mem_append, List.forall_mem_append]
  refine ⟨⟨⟨by simp [no], ?_⟩, by simp [no], c.back_allowed l.toSeparate h f i.rev.isLt⟩,
    by simp [no]⟩
  intro e he
  cases e with
  | none => trivial
  | some e =>
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp he
    obtain ⟨j, _, rfl⟩ := DigitRAM.log_access_iff.mp hk
    have hi : p.free+n ≤ stop p n := cursor_low ..
    exact ⟨Nat.le_add_right .., by omega, ((f.small i.rev.val).shift j).trans (Nat.le_add_right ..),
      i.rev.val, i.rev.isLt, j, .inl ⟨rfl,rfl⟩⟩

theorem Execution.indirect_safe (e : Execution W L p w C b P s z)
    (l : Layout W p n) (h : Input p C b s.mem) (f : Fits w C b)
    (wide : width n w ≤ (W.env 0).width) (live : s.halted = false)
    (code : At P s.pc (program s.pc)) (j : ℕ) (hj : j < ticks n)
    (v : State) (hv : v ∈ (run P j s).support) :
    Allowed p w C b s.mem (indirect v.mem P[v.pc]?) := by
  have lt := hj.trans_eq e.path.length.symm
  rw [e.accesses j lt v hv]
  exact log_allowed l h f wide live code _ (List.getElem_mem lt)

#print axioms log_allowed
#print axioms Execution.indirect_safe

end CVPRelease.TinyScan
