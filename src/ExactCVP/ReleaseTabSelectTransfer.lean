import ExactCVP.ReleaseTabSelectReplay

/-! Uniform operand and transient value bounds for the real selector. -/

namespace CVPRelease.TabSelect

open LinftySVP.Algorithm (Memory Program State run addressBits bits bits_mul_bound)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable TableAt RowAt)
open TableRows (distinct select score margin)
open LinftySVP.Algorithm (Instr step run_one run_add deterministicState instructionCost space
  bits_add_bound bits_sub_bound bits_emod_bound step_deterministic)
open LinftySVP.WordRAM.Compiler (InstructionBounds)

variable {W : Window} {B : Buffers} {c : Scalars} {p n w d T j k : ℕ}
    {X : IntTable p n} {y : Fin p → ℤ} {xs : List (Coeff n)}
    {A : Basis p n} {t : Fin p → ℚ} {qSq : ℚ}
    {P : Program} {a z : State} {E : Finset ℕ} {s v : Memory}

namespace Transfer

theorem input_comparison (l : Allocation W B p n xs.length) (h : Input B c X y xs s)
    (fit : Bounds c X y xs w) (data : w ≤ d) (stride : n.size ≤ d)
    (addr : addressBits W.hi ≤ d) (T : ℕ) :
    Input B c X y xs (comparison d T s) := by
  have cell {i : ℕ} {v : ℤ} (old : s i = v) (small : bits v ≤ d) :
      comparison d T s i = v := (comparison_eq (by rw [old]; omega)).trans old
  have ptr {i value : ℕ} (old : s i = (value : ℤ)) (le : value ≤ W.hi) :
      comparison d T s i = (value : ℤ) :=
    cell old ((Nat.size_le_size le).trans addr)
  have hd := h.args
  have ex := hd.extra
  have sc := l.scoring
  have sort := l.dedup.sort
  refine ⟨⟨⟨ptr ex.ambient ((Nat.le_add_left ..).trans sc.vEnd),
    ptr ex.matrix ((Nat.le_add_right ..).trans sc.xEnd),
    ptr ex.target ((Nat.le_add_right ..).trans sc.vEnd),
    ptr ex.scores ((Nat.le_add_right ..).trans sc.outEnd),
    ptr ex.ids ((Nat.le_add_right ..).trans l.idsEnd),
    ptr ex.output ((Nat.le_add_right ..).trans l.outEnd),
    cell ex.rank (fit.rank.trans data), cell ex.scale (fit.scale.trans data),
    cell ex.numerator (fit.numerator.trans data), cell ex.denominator (fit.denominator.trans data)⟩,
    ptr hd.source ((Nat.le_add_right ..).trans sort.pack.sourceEnd),
    ptr hd.raw sort.pack.count, cell hd.stride stride,
    ptr hd.keys ((Nat.le_add_right ..).trans sort.pack.destEnd),
    ptr hd.marks ((Nat.le_add_right ..).trans sort.idEnd),
    ptr hd.ids ((Nat.le_add_right ..).trans sort.output.bound),
    ptr hd.dense ((Nat.le_add_right ..).trans sc.zEnd)⟩, ?_, ?_, ?_⟩
  · exact fun i j => cell (h.matrix i j) ((fit.matrix i j).trans data)
  · exact fun i => cell (h.target i) ((fit.target i).trans data)
  · exact fun i j => cell (h.rows i j) ((fit.rows i j).trans data)

theorem trial (l : Allocation W B p n xs.length) (h : Input B c X y xs a.mem)
    (fit : Bounds c X y xs w) (wide : width p n xs.length w ≤ W.width)
    (rep : Represents c X y A t qSq) (live : a.halted = false)
    (allow : (W.env (a.pc+441)).width ≤ d) :
    ∃ b z j T, Trial b z j W.hi d T ∧ b.pc = a.pc ∧ Related a.mem a.mem b.mem d T := by
  let T := W.unit (a.pc+441) * ticks p n xs.length (DedupPayload.dataWidth xs.get)
    (distinct xs).length
  let b : State := { a with mem := comparison d T a.mem }
  have wd := wide
  rw [width_eq] at wd
  have area : addressBits W.hi ≤ addressBits (max W.hi (a.pc+441)) :=
    Nat.size_le_size (le_max_left ..)
  have budget := allow
  simp only [Window.env] at budget
  have inp : Input B c X y xs b.mem :=
    input_comparison l h fit (by omega) (by omega) (by omega) T
  have pc : At (padded b.pc) b.pc (program b.pc) := padded_at _
  obtain ⟨z, j, path, _⟩ := segment (L := a.pc+441)
    (selector_run l inp fit wide rep) (a := b) live pc le_rfl
  have cost : z.time ≤ b.time + T :=
    path.span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ path.bound) _)
  refine ⟨b, z, j, T, ⟨live, path.live, path.pc, path.span.run, cost,
    path.span.prefix.mono le_rfl allow, ?_⟩, rfl, start a.mem d T⟩
  intro i lt u mem
  obtain ⟨op, inside, fetch⟩ := MatVec.fetch_local path.actual rfl live pc i lt u mem
  exact ⟨op, fetch, QueryRAM.fragment_ordinary _ _ clean op inside⟩

end Transfer

/-- All actual operands, including indirect load and store values and
branch guards, and all changed cells at every prefix. No bound is asserted
on a dirty word that the program leaves alone. -/
structure WordTrace (P : Program) (a : State) (k b : ℕ) : Prop where
  operands : AtSteps P k a (fun m op => ∀ z ∈ operands m op, bits z ≤ b)
  changed : ∀ i ≤ k, ∀ v ∈ (run P i a).support, ∀ r, v.mem r = a.mem r ∨ bits (v.mem r) ≤ b

theorem word_trace (l : Allocation W B p n xs.length) (h : Input B c X y xs a.mem)
    (fit : Bounds c X y xs w) (wide : width p n xs.length w ≤ W.width)
    (rep : Represents c X y A t qSq) (live : a.halted = false) (code : At P a.pc (program a.pc))
    (actual : Edge.ExactRun W selector a.mem v k E)
    (allow : (W.env (a.pc+441)).width ≤ d) : WordTrace P a k (2*d+1) := by
  obtain ⟨b, z, j, T, trial, pc, start⟩ := Transfer.trial l h fit wide rep live allow
  have len := trial.long_enough pc live start actual
  constructor
  · intro i lt m mem _ op atPC
    obtain ⟨x, y, r⟩ := trial.replay pc live start (lt.le.trans len)
    rw [r.original P code, PMF.mem_support_pure_iff] at mem
    subst m
    exact (r.advance trial (lt.trans_le len)).2 P code op atPC
  · intro i le m mem index
    obtain ⟨x, y, r⟩ := trial.replay pc live start (le.trans len)
    rw [r.original P code, PMF.mem_support_pure_iff] at mem
    subst m
    exact (r.cells index).elim (fun small => .inr small.2) (fun same => .inl same.1)

#print axioms Transfer.input_comparison
#print axioms Transfer.trial
#print axioms word_trace

end CVPRelease.TabSelect
