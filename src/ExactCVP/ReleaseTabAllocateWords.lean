import ExactCVP.ReleaseTabAllocatePlaced

/-! Bounds for the contents of changed cells, including cells overwritten
before their first read. The old memory can contain arbitrarily large words. -/

namespace CVPRelease.TabAllocate

open LinftySVP.Algorithm (Memory Program State run addressBits bits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (TableAt RowAt ExactRun)
open TableRows (distinct select score margin)
open TabSelect (Scalars Buffers Represents answer dataWidth digits)

open LinftySVP.Algorithm (Instr deterministicState run_add bits_add_bound bits_mul_bound)
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open TabSelect (WordTrace)

variable {P : Program} {a b z : State} {i j d H : ℕ}

/-- Classify the three instruction forms used by the setup proof. -/
def direct (op : Instr) : Bool := match op with
  | .const .. => true
  | .add .. => true
  | .sub .. => false
  | .mul .. => true
  | .ediv .. => false
  | .emod .. => false
  | .load .. => false
  | .store .. => false
  | .jmpPos .. => false
  | .randBit .. => false
  | .halt => false

theorem preparation_direct (pc : ℕ) :
    (fragment ctl (lowered prepare) pc).all direct = true := rfl

theorem direct_bounds {op : Instr} (ok : direct op = true)
    (bd : InstructionBounds H d a.mem op) :
    (∀ x ∈ operands a.mem op, bits x ≤ 2*d+1) ∧
    ∀ q, (deterministicState a op).mem q = a.mem q ∨
      bits ((deterministicState a op).mem q) ≤ 2*d+1 := by
  have put (p : ℕ) (y : ℤ) (hy : bits y ≤ 2*d+1) (q : ℕ) :
      a.mem.update p y q = a.mem q ∨ bits (a.mem.update p y q) ≤ 2*d+1 := by
    by_cases h : q = p
    · exact .inr (by simpa [h] using hy)
    · exact .inl (by simp [Finsupp.update_apply, h])
  cases op with
  | const p x =>
    have h := bd.2
    exact ⟨by simp [operands]; omega, put p x (by omega)⟩
  | add p r t | mul p r t =>
    have hr := bd.2.2.2.1
    have ht := bd.2.2.2.2
    refine ⟨by simp [operands]; omega, ?_⟩
    first
    | exact put p _ ((bits_add_bound _ _ hr ht).trans (by omega))
    | exact put p _ ((bits_mul_bound (a.mem r) (a.mem t)).trans (by omega))
  | _ => contradiction

theorem prepare_trace {W : Window} {L : ℕ}
    (head : TabSelect.Segment W L prepare P a b 20 20 prepWrites)
    (live : a.halted = false) (code : At P a.pc (fragment ctl (lowered prepare) a.pc))
    (allow : (W.env L).width ≤ d) : WordTrace P a 20 (2*d+1) := by
  have bd : PrefixBounds P a 20 W.hi d := head.span.prefix.mono le_rfl allow
  have fetch (i : ℕ) (lt : i < 20) (v : State) (mem : v ∈ (run P i a).support) :
      ∃ op, direct op = true ∧ P[v.pc]? = some op ∧ InstructionBounds W.hi d v.mem op := by
    obtain ⟨op, inside, atPC⟩ := MatVec.fetch_local head.actual rfl live code i lt v mem
    have alive := MatVec.live_prefix head.span.run head.live lt.le mem
    exact ⟨op, List.all_eq_true.mp (preparation_direct _) _ inside, atPC,
      bd i lt v mem alive op atPC⟩
  constructor
  · intro i lt v mem _ op atPC
    obtain ⟨o, good, loc, h⟩ := fetch i lt v mem
    obtain rfl := Option.some.inj (atPC.symm.trans loc)
    exact (direct_bounds good h).1
  · intro i le v mem q
    induction i generalizing v with
    | zero =>
      obtain rfl : v = a := (PMF.mem_support_pure_iff ..).mp mem
      exact .inl rfl
    | succ i ih =>
      rw [run_add, PMF.mem_support_bind_iff] at mem
      obtain ⟨r, prev, after⟩ := mem
      obtain ⟨op, good, loc, h⟩ := fetch i le r prev
      have alive := MatVec.live_prefix head.span.run head.live (by omega) prev
      have ordinary : QueryRAM.ordinary op = true := by cases op <;> first | rfl | contradiction
      rw [TabSelect.Transfer.deterministic alive loc ordinary, PMF.mem_support_pure_iff] at after
      subst v
      rcases (direct_bounds good h).2 q with same | small
      · rw [same]; exact ih (by omega) r prev
      · exact .inr small

theorem join_trace (path : run P i a = PMF.pure b)
    (x : WordTrace P a i d) (y : WordTrace P b j d) : WordTrace P a (i+j) d := by
  constructor
  · intro n lt v mem
    by_cases h : n < i
    · exact x.operands n h v mem
    rw [show n = i+(n-i) by omega, run_add, path, PMF.pure_bind] at mem
    exact y.operands _ (by omega) v mem
  · intro n le v mem q
    by_cases h : n ≤ i
    · exact x.changed n h v mem q
    rw [show n = i+(n-i) by omega, run_add, path, PMF.pure_bind] at mem
    rcases y.changed _ (by omega) v mem q with same | small
    · rw [same]
      exact x.changed i le_rfl b (by rw [path]; simp) q
    · exact .inr small

def transient (F pc m l u w : ℕ) := 2 * wordLimit F pc m l u w + 1

variable {m l u w : ℕ} {D : Bases} {c : Scalars} {s v : Memory}
    {X : IntTable m l} {y : Fin m → ℤ} {xs : List (Coeff l)}
    {A : Basis m l} {t : Fin m → ℚ} {qSq : ℚ}

theorem Call.trace (e : Call P D c X y A t qSq xs a b z j)
    (h : Below D m l xs.length) (rep : Represents c X y A t qSq)
    (live : a.halted = false) (code : At P a.pc (program a.pc)) :
    WordTrace P a (20+j) (transient D.free a.pc m l xs.length (dataWidth c X y xs)) := by
  have budget := word_bound D.free a.pc m l xs.length (dataWidth c X y xs)
  have first := prepare_trace e.setup live (sites code).1 budget
  have pc : b.pc + 441 = a.pc + 461 := by rw [show b.pc = a.pc+20 from e.setup.pc]
  rw [← pc] at budget
  have tail := TabSelect.word_trace (h.layout _) e.ready (TabSelect.bounds_data ..)
    le_rfl rep e.setup.live e.site e.suffix.actual budget
  exact join_trace e.setup.span.run first tail

#print axioms direct
#print axioms preparation_direct
#print axioms prepare_trace
#print axioms join_trace
#print axioms transient
#print axioms Call.trace

end CVPRelease.TabAllocate
