import ExactCVP.ReleaseFuelRateAccess

/-!
# All operands, including values behind indirect pointers

For the proof only, replace each oversized initial word by one whose
bit length exceeds the entire time budget. This preserves every input.
Such a word cannot be consumed by the second execution. Coupling the
two runs shows that neither can the original execution consume the
corresponding uninitialized value. This also covers stores and branches.
-/
namespace CVPRelease.FuelRate

open LinftySVP.Algorithm (Program Memory State Instr bits run deterministicState run_one
  bits_add_bound bits_sub_bound bits_mul_bound bits_emod_bound)
open LinftySVP.Layered (operands AtSteps)
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open FinishRate (size_self)
open CVP.Parameters (Cost HasRate)

variable {c : Call} {s z : State} {w b T a k : ℕ} {H : Program} {m v : Memory}

def wordBits (w : ℕ) := 2*operand w + 1

theorem wordBits_rate {X : Cost} (h : HasRate X 0) :
    HasRate (fun n L => wordBits (X n L)) 0 :=
  LinkRate.succ_rate le_rfl (LinkRate.scale_rate 2 (operand_rate h))

private theorem enough (w : ℕ) : 2*w ≤ wordBits w := by
  unfold wordBits operand FinishRate.word FinishRate.address
  omega

/-- Keeping the actual small words suffices to keep the entire entry. -/
theorem Ready.replace (h : Ready c s) (sm : Small c w)
    (keep : ∀ i, bits (s.mem i) ≤ wordBits w → v i = s.mem i) : Ready c {s with mem := v} := by
  have wide := enough w
  have small : w ≤ wordBits w := by omega
  have word {i : ℕ} {z : ℤ} (eq : s.mem i = z) (le : bits z ≤ w) : v i = z :=
    (keep i (by rw [eq]; exact le.trans small)).trans eq
  have addr {i p : ℕ} (eq : s.mem i = (p : ℤ)) (le : p ≤ c.plan.free) : v i = (p : ℤ) :=
    word eq ((Nat.size_le_size le).trans sm.suffix.cursor)
  have grid := h.grid
  have ext := h.extras
  have bounds := h.bounds
  obtain ⟨x,y,moves,num,roots,cnt,free⟩ := h.pointers
  have score := ScoreRAM.cleared_bits c.A c.t 0
  have data : ScoreRAM.wireWidth c.A c.t 0 ≤ wordBits w := by
    unfold ScoreRAM.wireWidth
    exact max_le ((Nat.mul_le_mul_left 2 sm.suffix.wire).trans wide) (Nat.zero_le _)
  have row := CorrBatch.inputWidth_le.mp sm.suffix.coords
  refine ⟨⟨⟨⟨word grid.rows ((size_self c.m).trans sm.suffix.rows),
    word grid.cols ((size_self c.n).trans sm.suffix.cols),word grid.base sm.source⟩,
    word grid.depth sm.suffix.depth,word grid.num sm.x,word grid.den sm.y⟩,h.high,?_,
    ⟨word ext.cap sm.suffix.allowance,
      word ext.multiplier ((Twice.denominator_bits ..).trans sm.suffix.wire),
      word ext.numerator sm.suffix.num,word ext.denominator sm.suffix.den⟩,
    ⟨addr x ((Nat.le_add_right ..).trans bounds.matrixEnd),
      addr y ((Nat.le_add_right ..).trans bounds.targetEnd),
      addr moves ((Nat.le_add_right ..).trans bounds.movesEnd),word num sm.suffix.moves,
      addr roots ((Nat.le_add_right ..).trans bounds.rootsEnd),word cnt sm.suffix.roots,
      addr free le_rfl⟩,bounds,h.matrixHigh,h.targetHigh,⟨?_,?_,?_,?_⟩,h.live,h.pc⟩,
    h.valid,h.positive⟩
  · intro i
    exact word (h.fields i) ((Input.field_width (List.mem_append_left
      (Spec.fractions (List.ofFn c.t)) (List.get_mem _ i))).trans sm.suffix.wire)
  · intro i j
    exact (keep _ (by rw [h.arrays.matrix i j]; exact (score.1 i j).trans data)).trans
      (h.arrays.matrix i j)
  · intro i
    exact (keep _ (by rw [h.arrays.target i]; exact (score.2 i).trans data)).trans
      (h.arrays.target i)
  · intro i x eq j
    exact word (h.arrays.moves i x eq j) (row.2 x (List.mem_of_getElem? eq) j)
  · intro i x eq j
    exact word (h.arrays.rows i x eq j) (row.1 x (List.mem_of_getElem? eq) j)

private def Related (b T : ℕ) (m v : Memory) : Prop :=
  ∀ i, (v i = m i ∧ bits (m i) ≤ b) ∨ T < bits (v i)

private theorem comparison (h : Ready c s) (sm : Small c w) :
    ∃ v, Ready c {s with mem := v} ∧ Related (wordBits w) c.price s.mem v := by
  let f (x : ℤ) := if bits x ≤ wordBits w then x else ((2^c.price : ℕ) : ℤ)
  have zero : f 0 = 0 := ite_eq_left (Nat.zero_le _)
  let v := Finsupp.mapRange f zero s.mem
  have eq (i : ℕ) (le : bits (s.mem i) ≤ wordBits w) : v i = s.mem i := by
    rw [show v i = f (s.mem i) from Finsupp.mapRange_apply]
    exact ite_eq_left le
  refine ⟨v,h.replace sm eq,fun i => ?_⟩
  by_cases le : bits (s.mem i) ≤ wordBits w
  · exact .inl ⟨eq i le,le⟩
  · right
    rw [show v i = f (s.mem i) from Finsupp.mapRange_apply]
    dsimp only [f]
    rw [ite_eq_right le]
    exact Nat.lt_size.mpr le_rfl

private theorem Related.read (h : Related b T m v) (le : bits (v a) ≤ T) :
    v a = m a ∧ bits (m a) ≤ b :=
  (h a).resolve_right (Nat.not_lt.mpr le)

private theorem Related.write (h : Related b T m v) (d : ℕ) (x : ℤ) (le : bits x ≤ b) :
    Related b T (m.update d x) (v.update d x) := by
  intro j
  by_cases eq : j = d
  · subst j
    simp only [Finsupp.update_apply]
    exact .inl ⟨rfl,le⟩
  · simp only [Finsupp.update_apply,ite_eq_right eq]
    exact h j

private theorem advance {op : Instr} {pc cells : ℕ} (h : Related (2*b+1) T m v)
    (safe : InstructionBounds cells b m op)
    (paid : ∀ x ∈ operands v op, bits x ≤ T) (ok : GridRAM.ordinary op = true) :
    (∀ x ∈ operands m op, bits x ≤ 2*b+1) ∧
    (op.exec pc v).1 = (op.exec pc m).1 ∧
    Related (2*b+1) T (op.exec pc m).2 (op.exec pc v).2 := by
  cases op with
  | halt | randBit => contradiction
  | const d x =>
    have le := safe.2.trans (show b ≤ 2*b+1 by omega)
    exact ⟨by simpa [operands] using le,rfl,h.write d x le⟩
  | jmpPos r target =>
    have read := h.read (a := r) (paid _ (by simp [operands]))
    simp only [operands,FasterSVP.RAM.Instr.exec,read.1]
    exact ⟨by simpa using read.2,trivial,h⟩
  | load d r =>
    have ptr := h.read (a := r) (paid _ (by simp [operands]))
    have src := h.read (a := (m r).toNat) (paid _ (by simp [operands,ptr.1]))
    simp only [FasterSVP.RAM.Instr.exec,ptr.1,src.1]
    exact ⟨by simp [operands,ptr.2,src.2],trivial,h.write _ _ src.2⟩
  | store r s =>
    have ptr := h.read (a := r) (paid _ (by simp [operands]))
    have src := h.read (a := s) (paid _ (by simp [operands]))
    simp only [FasterSVP.RAM.Instr.exec,ptr.1,src.1]
    exact ⟨by simp [operands,ptr.2,src.2],trivial,h.write _ _ src.2⟩
  | add d l r | sub d l r | mul d l r | ediv d l r | emod d l r =>
    have left := h.read (a := l) (paid _ (by simp [operands]))
    have right := h.read (a := r) (paid _ (by simp [operands]))
    simp only [FasterSVP.RAM.Instr.exec,left.1,right.1]
    refine ⟨by simp [operands,left.2,right.2],trivial,h.write _ _ ?_⟩
    have lx := safe.2.2.2.1
    have rx := safe.2.2.2.2
    first
    | exact (bits_add_bound _ _ lx rx).trans (by omega)
    | exact (bits_sub_bound _ _ lx rx).trans (by omega)
    | exact (bits_mul_bound _ _).trans (by omega)
    | exact (Setup.div_bits _ _).trans (by omega)
    | exact (bits_emod_bound _ _).trans (by omega)


theorem Placed.ordinary (h : Placed c H s z k) {j : ℕ} {x : State} {op : Instr}
    (lt : j < k) (mem : x ∈ (run H j s).support) (fetch : H[x.pc]? = some op) :
    GridRAM.ordinary op = true := by
  obtain ⟨_,_,_,_,p,rfl⟩ := h.stages
  obtain ⟨a,get,on,free⟩ := p.fetch lt mem
  have eq := Option.some.inj (get.symm.trans fetch)
  subst op
  cases a <;> first | rfl | contradiction | exact (free _ rfl).elim

/-- Full operand bounds, including data values at indirect loads, store
sources, and tested registers. The alternative memory exists only in
this proof. No second run is part of the program or its price. -/
theorem Placed.access (h : Placed c H s z k) (sm : Small c w) (cap : c.cap ≤ w) :
    AtSteps H k s (Correction.Access c.limit (wordBits w)) := by
  obtain ⟨v,hv,rel⟩ := comparison h.ready sm
  let a := {s with mem := v}
  have site : Guest.Placed H a.pc (ListFuel.program a.pc) := by
    obtain ⟨_,_,_,_,p,_⟩ := h.stages
    exact p.first.here
  obtain ⟨u,b,alt⟩ := placed hv site
  have safe := h.bounds sm cap
  have old := Correction.paid_access h.law safe h.time
  have other := Correction.paid_access alt.law (alt.bounds sm cap) alt.time
  obtain ⟨x,op,hx,x0,_,step,_⟩ := h.bill
  have mem (j : ℕ) (le : j ≤ k) : x j ∈ (run H j s).support := by rw [hx j le]; simp
  have coupled (j : ℕ) (hj : j ≤ k) :
      j ≤ b ∧ ∃ y : State, run H j a = PMF.pure y ∧ y.pc = (x j).pc ∧
        Related (wordBits w) c.price (x j).mem y.mem ∧
        ∀ l, l+1 = j → ∀ r ∈ operands (x l).mem (op l), bits r ≤ wordBits w := by
    induction j with
    | zero =>
      rw [x0]
      exact ⟨Nat.zero_le _,a,rfl,rfl,rel,fun l eq => by omega⟩
    | succ j ih =>
      obtain ⟨le,y,hy,pc,agree,_⟩ := ih (Nat.le_of_succ_le hj)
      have before := h.inside j hj _ (mem _ (Nat.le_of_succ_le hj))
      have lt : j < b := by
        apply lt_of_le_of_ne le
        intro eq
        rw [eq,alt.law] at hy
        have same := Correction.pure_eq hy
        have ret : y.pc = s.pc+790 := same ▸ alt.pc
        omega
      have seen : y ∈ (run H j a).support := by rw [hy]; simp
      have on := (alt.inside j lt _ seen).2.2
      obtain ⟨get,go⟩ := step j hj
      have ok := h.ordinary hj (mem _ (Nat.le_of_succ_le hj)) get
      have get' : H[y.pc]? = some (op j) := pc ▸ get
      have safeOp := safe j hj _ (mem _ (Nat.le_of_succ_le hj)) before.2.2 _ get
      have paid := (other j lt _ seen on _ get').2
      obtain ⟨small,next,post⟩ := advance (pc := (x j).pc) agree safeOp paid ok
      have law : x (j+1) = deterministicState (x j) (op j) := by
        rw [run_one,GridRAM.ordinary_step ok before.2.2 get] at go
        exact Correction.pure_eq go.symm
      refine ⟨lt,deterministicState y (op j),?_,?_,?_,?_⟩
      · rw [Input.continue_run hy,run_one,GridRAM.ordinary_step ok on get']
      · rw [law]
        change ((op j).exec y.pc y.mem).1 = _
        rw [pc]
        exact next
      · rw [law]
        change Related _ _ _ (((op j).exec y.pc y.mem).2)
        rw [pc]
        exact post
      · intro l eq
        exact Nat.succ.inj eq ▸ small
  intro j hj t ht live o get
  have addr := (old j hj t ht live o get).1
  rw [hx j hj.le, PMF.mem_support_pure_iff] at ht
  subst t
  have eq := Option.some.inj (get.symm.trans (step j hj).1)
  subst o
  obtain ⟨_,_,_,_,_,read⟩ := coupled (j+1) hj
  exact ⟨addr,read j rfl⟩

theorem Placed.write_bound (h : Placed c H s z k) (sm : Small c w) (cap : c.cap ≤ w) :
    GridRAM.WriteBound H s k (2*wordBits w+1) := by
  intro j hj t ht op get a hit y hy
  have ok := h.ordinary hj ht get
  have live := (h.inside j hj t ht).2.2
  rw [GridRAM.ordinary_step ok live get, PMF.mem_support_pure_iff] at hy
  subst y
  have bound := h.access sm cap j hj t ht live op get
  refine GridRAM.result_bits ok bound.bounds ?_ hit
  intro e he
  have read := bound.2
  cases op <;> simp only [Chunks.indirect, Option.some.injEq, reduceCtorEq] at he
  all_goals subst e
  all_goals exact read _ (by simp [operands])

#print axioms wordBits
#print axioms wordBits_rate
#print axioms Ready.replace
#print axioms Placed.access
#print axioms Placed.write_bound

end CVPRelease.FuelRate
