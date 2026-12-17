module

public import LinftySVP.Layered.Main.Obligations

@[expose] public section


/-! Local certificate families, their injection into the fixed image, and
charged deterministic refinements. The fuel witness is chosen before `L`. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Kit
open Algorithm Structured Model
open scoped Classical

open Constructors Resources ResourceRulesReturning LinkedBounds

/-- The trace consumes `k` real instructions at a known location in caller text.
`L` also bounds jump targets. The functional execution applies at any location. -/
structure Span (w : Window) (L : ℕ) (prog : Program) (s u : State) (k : ℕ) : Prop where
  run : run prog k s = PMF.pure u
  «prefix» : PrefixBounds prog s k w.hi (w.env L).width
  time : u.time ≤ s.time + w.unit L * k

theorem Span.join {w L prog s u v k j} (f : Span w L prog s u k) (g : Span w L prog u v j) :
    Span w L prog s v (k+j) := by
  refine ⟨by rw [run_add,f.run,PMF.pure_bind]; exact g.run,
    f.prefix.append f.run (fun t ht => (PMF.mem_support_pure_iff _ _).mp ht ▸ g.prefix),?_⟩
  rw [Nat.mul_add]; have := f.time; have := g.time; omega

/-- A deterministic path in fixed text. The return state is chosen before the
caller program and limit. Only the initial memory is fixed by this judgment. -/
def Steps (w : Window) (t : Text) (m u : Memory) (k : ℕ) : Prop :=
  ∀ s : State, s.mem = m → ∃ z : State, z.mem = u ∧ z.pc = s.pc + (lowered t).size ∧
    (s.halted = false → z.halted = false) ∧ ∀ prog, s.halted = false →
      At prog s.pc (fragment ctl (lowered t) s.pc) → ∀ L, s.pc+(lowered t).size ≤ L → Span w L prog s z k

/-- A component checks only the operands actually read. Scratch cells may
contain arbitrary words until initialized. -/
def safeOp (w : Window) (m : Memory) (op : Op) : Prop :=
  (∀ a ∈ memoryAddresses m op.instruction, a < w.hi) ∧
  ∀ z ∈ operands m op.instruction, bits z ≤ (w.env 0).width

theorem width_mono (w : Window) (L : ℕ) : (w.env 0).width ≤ (w.env L).width := by
  have h := Nat.size_le_size (le_max_left w.hi L)
  simpa [Window.env,addressBits,FasterSVP.RAM.bitsN] using Nat.add_le_add_right (Nat.add_le_add_left h w.width) 2

theorem op_bounds {w m op} (h : safeOp w m op) (L : ℕ) :
    WordRAM.Compiler.InstructionBounds w.hi (w.env L).width m op.instruction ∧
    FitsPrice (addressBits (max w.hi L)) (w.env L).width m op.instruction := by
  have read z hz := (h.2 z hz).trans (width_mono w L)
  have addr a ha := (h.1 a ha).trans_le (address_bound w.hi L)
  have localAddr := h.1
  cases op <;> simp_all [Op.instruction,WordRAM.Compiler.InstructionBounds,FitsPrice,pricedAddresses,
    memoryAddresses,operands]

namespace Steps

theorem skip (w : Window) (m : Memory) : Steps w .skip m m 0 := by
  rintro s rfl
  refine ⟨s,rfl,(Nat.add_zero _).symm,id,fun _ _ _ _ _ => ⟨rfl,?_,by simp⟩⟩
  intro j hj; omega

theorem atom {w m} (op : Named.Op (Fin 256)) (det : ∀ d, op.lower bank 0 ≠ .fairBit d)
    (safe : safeOp w m (op.lower bank 0)) : Steps w (.atom op) m ((op.lower bank 0).eval m false) 1 := by
  rintro s rfl
  let c := Deterministic.atom ctl (op.lower bank 0) det
  refine ⟨c.result s,Deterministic.atom_memory ..,c.result_pc s,c.result_running s,?_⟩
  intro prog live placed L _
  obtain ⟨bounds,paid⟩ := op_bounds safe L
  refine ⟨c.correct _ _ live placed,one _ _ _ _ _ ?_ bounds,?_⟩
  · simpa [fragment,locations,Event.instruction,Named.Stmt.lower] using placed 0 (by simp [fragment,locations,Named.Stmt.lower])
  · simpa [c,Window.unit] using Nat.add_le_add_left (cost_le_price paid) s.time

theorem seq {w a b m u v k j} (f : Steps w a m u k) (g : Steps w b u v j) :
    Steps w (.seq a b) m v (k+j) := by
  intro s hs
  obtain ⟨z,hm,hpc,hl,hz⟩ := f s hs
  obtain ⟨y,hy,ypc,yl,hr⟩ := g z hm
  refine ⟨y,hy,by rw [ypc,hpc]; exact Nat.add_assoc ..,yl ∘ hl,?_⟩
  intro prog live placed L place
  change s.pc+((lowered a).size+(lowered b).size) ≤ L at place
  exact (hz prog live placed.first L (by omega)).join
    (hr prog (hl live) (hpc ▸ placed.second) L (by omega))

theorem testSpan {w : Window} {L : ℕ} {p : Program} {s : State} {r target : ℕ}
    (live : s.halted = false) (placed : p[s.pc]? = some (.jmpPos r target))
    (targetBound : target ≤ L) (reg : r < w.hi) (word : bits (s.mem r) ≤ (w.env 0).width) :
    Span w L p s (testState r target s) 1 := by
  have a := (Nat.size_le.mp (le_refl (addressBits (max w.hi L))))
  change max w.hi L < 2^addressBits (max w.hi L) at a
  have fits : FitsPrice (addressBits (max w.hi L)) (w.env L).width s.mem (.jmpPos r target) := by
    simpa [FitsPrice,pricedAddresses,operands] using And.intro
      (And.intro ((reg.le.trans (le_max_left ..)).trans_lt a) ((targetBound.trans (le_max_right ..)).trans_lt a))
      (word.trans (width_mono w L))
  refine ⟨test_run live placed,one _ _ _ _ _ placed reg,?_⟩
  rw [Nat.mul_one]
  exact Nat.add_le_add_left (cost_le_price fits) s.time

theorem transferSpan {w : Window} {L : ℕ} {p : Program} {s : State} {target : ℕ}
    (live : s.halted = false) (placed : At p s.pc [.const ctl 1,.jmpPos ctl target])
    (targetBound : target ≤ L) (reg : ctl < w.hi) : Span w L p s (transfer ctl target s) 2 := by
  have hw : 1 ≤ (w.env L).width := by simp [Window.env]
  have addr := (reg.trans_le (address_bound w.hi L))
  have oneWord : bits (1:ℤ) ≤ (w.env L).width := hw
  have ta : target < 2^addressBits (max w.hi L) := targetBound.trans_lt ((le_max_right w.hi L).trans_lt (Nat.size_le.mp (le_refl _)))
  have first := @cost_le_price (addressBits (max w.hi L)) (w.env L).width s.mem (.const ctl 1) (by
    simpa [FitsPrice,pricedAddresses,memoryAddresses,operands] using And.intro addr oneWord)
  have second := @cost_le_price (addressBits (max w.hi L)) (w.env L).width (s.mem.update ctl 1) (.jmpPos ctl target) (by
    simpa [FitsPrice,pricedAddresses,operands] using And.intro (And.intro addr ta) oneWord)
  refine ⟨run_transfer _ _ _ _ live placed,transfer_prefix _ _ _ _ _ _ live placed reg hw,?_⟩
  change s.time + instructionCost s.mem (.const ctl 1) + instructionCost (s.mem.update ctl 1) (.jmpPos ctl target) ≤ _
  unfold Window.unit; omega

theorem ifTrue {w r a b m u k} (h : 0 < m r.val) (reg : ctl < w.hi)
    (word : bits (m r.val) ≤ (w.env 0).width) (yes : Steps w a m u k) :
    Steps w (.ifPos r a b) m u (1+k) := by
  rintro s rfl
  let x := testState r.val (s.pc+(lowered b).size+3) s
  have pc : x.pc = s.pc+(lowered b).size+3 := by simp [x,testState_pc,h]
  obtain ⟨y,hy,ypc,yl,run⟩ := yes x rfl
  refine ⟨y,hy,by rw [ypc,pc]; change _ = s.pc+((lowered a).size+(lowered b).size+3); omega,fun _ => yl rfl,?_⟩
  intro prog live placed L bound
  change s.pc+((lowered a).size+(lowered b).size+3) ≤ L at bound
  obtain ⟨head,_,_,branch⟩ := Returning.if_parts placed
  have rr : r.val < w.hi := r.isLt.trans reg
  change prog[s.pc]? = some (.jmpPos (bank.address 0 r) (s.pc+(lowered b).size+3)) at head
  rw [show bank.address 0 r = r.val from Nat.zero_add _] at head
  exact (testSpan (w := w) (L := L) live head (by omega) rr word).join (run prog rfl (pc ▸ branch) L (by omega))

theorem ifFalse {w r a b m u k} (h : ¬0 < m r.val) (reg : ctl < w.hi)
    (word : bits (m r.val) ≤ (w.env 0).width) (no : Steps w b m u k) :
    Steps w (.ifPos r a b) m (u.update ctl 1) (1+k+2) := by
  rintro s rfl
  let x := testState r.val (s.pc+(lowered b).size+3) s
  have pc : x.pc = s.pc+1 := by simp [x,testState_pc,h]
  obtain ⟨y,hy,ypc,yl,run⟩ := no x rfl
  let target := s.pc+(lowered b).size+3+(lowered a).size
  refine ⟨transfer ctl target y,by simp [hy],by rw [transfer_pc]; change target = s.pc+((lowered a).size+(lowered b).size+3); dsimp [target]; omega,fun _ => rfl,?_⟩
  intro prog live placed L bound
  change s.pc+((lowered a).size+(lowered b).size+3) ≤ L at bound
  obtain ⟨head,branch,back,_⟩ := Returning.if_parts placed
  have rr : r.val < w.hi := r.isLt.trans reg
  change prog[s.pc]? = some (.jmpPos (bank.address 0 r) (s.pc+(lowered b).size+3)) at head
  rw [show bank.address 0 r = r.val from Nat.zero_add _] at head
  exact ((testSpan (w := w) (L := L) live head (by omega) rr word).join (run prog rfl (pc ▸ branch) L (by omega))).join
    (transferSpan (yl rfl) (by simpa only [ypc,pc,target] using back) (by dsimp [target]; omega) reg)

theorem whileDone {w r body m} (off : ¬0 < m r.val) (reg : ctl < w.hi)
    (word : bits (m r.val) ≤ (w.env 0).width) : Steps w (.whilePos r body) m (m.update ctl 1) 3 := by
  rintro s rfl
  let x := testState r.val (s.pc+3) s
  have pc : x.pc = s.pc+1 := by simp [x,testState_pc,off]
  let target := s.pc+(lowered body).size+5
  refine ⟨transfer ctl target x,rfl,by rw [transfer_pc]; change _ = s.pc+((lowered body).size+5); dsimp [target]; omega,fun _ => rfl,?_⟩
  intro prog live placed L bound
  change s.pc+((lowered body).size+5) ≤ L at bound
  obtain ⟨head,back,_,_⟩ := At.whileParts placed
  rw [show bank.address 0 r = r.val from Nat.zero_add _] at head
  exact (testSpan (w := w) (L := L) live head (by omega) (r.isLt.trans reg) word).join
    (transferSpan rfl (pc ▸ back) (by dsimp [target]; omega) reg)

theorem whileMore {w r body m u v k j} (pos : 0 < m r.val) (reg : ctl < w.hi)
    (word : bits (m r.val) ≤ (w.env 0).width) (step : Steps w body m u k)
    (rest : Steps w (.whilePos r body) (u.update ctl 1) v j) : Steps w (.whilePos r body) m v (1+k+2+j) := by
  rintro s rfl
  let x := testState r.val (s.pc+3) s
  have pc : x.pc = s.pc+3 := by simp [x,testState_pc,pos]
  obtain ⟨y,hy,ypc,yl,bodyRun⟩ := step x rfl
  let back := transfer ctl s.pc y
  have bpc : back.pc = s.pc := transfer_pc ..
  obtain ⟨z,hz,zpc,zl,loopRun⟩ := rest back (by simp [back,hy])
  refine ⟨z,hz,by rwa [bpc] at zpc,fun _ => zl rfl,?_⟩
  intro prog live placed L bound
  obtain ⟨head,_,branch,edge⟩ := At.whileParts placed
  rw [show bank.address 0 r = r.val from Nat.zero_add _] at head
  have big : s.pc+((lowered body).size+5) ≤ L := bound
  exact (((testSpan (w := w) (L := L) live head (by omega) (r.isLt.trans reg) word).join
    (bodyRun prog rfl (pc ▸ branch) L (by omega))).join
    (transferSpan (yl rfl) (by simpa only [ypc,pc] using edge) (by omega) reg)).join
    (loopRun prog rfl (bpc ▸ placed) L (bpc ▸ bound))

end Steps

abbrev Ops := List (Named.Op (Fin 256))

def evalBlock : Ops → Memory → Memory
  | [], m => m
  | op :: ops, m => evalBlock ops ((op.lower bank 0).eval m false)

def safeBlock (w : Window) : Ops → Memory → Prop
  | [], _ => True
  | op :: ops, m => (∀ d, op.lower bank 0 ≠ .fairBit d) ∧ safeOp w m (op.lower bank 0) ∧
      safeBlock w ops ((op.lower bank 0).eval m false)

theorem Steps.block {w m} (ops : Ops) (safe : safeBlock w ops m) : Steps w (Layered.block ops) m (evalBlock ops m) ops.length := by
  induction ops generalizing m with
  | nil => exact Steps.skip w m
  | cons op ops ih => simpa only [Layered.block,evalBlock,List.length_cons,Nat.add_comm 1] using
      (Steps.atom op safe.1 safe.2.1).seq (ih safe.2.2)

namespace Realization
end Realization

/-- A packet owns the bank, the separate break cell and its own window.
Addresses in a caller's parked interval remain available to a frame. -/
def footprint (w : Window) := Finset.range 258 ∪ Finset.Ico w.ptr w.hi

theorem domain_eq (w : Window) (len : ℕ) (room : w.ptr+len+1 ≤ w.hi) :
    footprint w = bankFootprint bank 0 ∪ (cellRange w.ptr (len+1) ∪
      ({257} ∪ cellRange (w.ptr+len+1) (w.hi-(w.ptr+len+1)))) := by
  ext i
  simp only [footprint,bankFootprint,Named.Allocation.cells,Finset.mem_insert,Finset.mem_union,
    Finset.mem_range,Finset.mem_Ico,Finset.mem_singleton,cellRange]
  change _ ↔ (i = 256 ∨ 0 ≤ i ∧ i < 256) ∨ _
  omega

/-- Observable packet data on a physical memory. Register contents other than
0, 1 and 2, and all words beyond the break, are unconstrained. -/
structure PacketData (w : Window) (xs : List ℤ) (m : Memory) : Prop where
  base : m 0 = w.ptr
  brkReg : m 1 = 257
  top : m 2 = w.hi
  brk : m 257 = (w.ptr+xs.length+1 : ℕ)
  room : w.ptr+xs.length+1 ≤ w.hi
  head : m w.ptr = xs.length
  word : ∀ i (hi : i < xs.length), m (w.ptr+1+i) = xs[i]

theorem PacketData.packet {w xs m} (h : PacketData w xs m) : packet w xs (Heap.slice (footprint w) m) := by
  have above := w.above
  have cell : (257 ↦ₕ (w.ptr+xs.length+1 : ℕ)) (Heap.slice {257} m) :=
    Heap.slice_congr (fun i hi => by obtain rfl := Finset.mem_singleton.mp hi; exact_mod_cast h.brk)
  let vals := fun r : Fin 256 => m r.val
  have regs : Regs bank 0 vals (Heap.slice (bankFootprint bank 0) m) := by
    simpa [Regs,bankFootprint] using (slice_regs (bank := bank) (holes := ∅) (fun r _ => by simp [bank,vals]))
  have arr : IsArray w.ptr ((xs.length : ℤ)::xs) (Heap.slice (cellRange w.ptr (xs.length+1)) m) := by
    apply Heap.slice_congr
    intro i hi
    obtain ⟨lo,lt⟩ := Finset.mem_Ico.mp hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
    cases j with
    | zero => simpa using h.head
    | succ j =>
      have hj : j < xs.length := by omega
      simpa [Nat.add_assoc,Nat.add_comm 1 j,hj] using h.word j hj
  refine ⟨vals,⟨h.base,h.brkReg,h.top⟩,?_⟩
  rw [domain_eq w xs.length h.room,pool_parts]
  simp only [h.room,true_and]
  refine slice_sep ?_ regs ?_
  · apply Finset.disjoint_left.mpr
    intro i hi
    change i ∈ insert 256 (Finset.Ico 0 256) at hi
    simp only [Finset.mem_insert,Finset.mem_Ico] at hi
    simp [cellRange]; omega
  refine slice_sep ?_ arr ?_
  · apply Finset.disjoint_left.mpr
    intro i hi
    obtain ⟨lo,lt⟩ := Finset.mem_Ico.mp hi
    simp [cellRange]; omega
  refine slice_sep ?_ cell ⟨m,rfl⟩
  simp [cellRange]; omega

def writesIn (d : Finset ℕ) : Ops → Memory → Prop
  | [], _ => True
  | op :: ops, m => (op.lower bank 0).writeAddress m ∈ d ∧ writesIn d ops ((op.lower bank 0).eval m false)

theorem evalBlock_frame {d ops m} (h : writesIn d ops m) : SameOutside d m (evalBlock ops m) := by
  induction ops generalizing m with
  | nil => exact SameOutside.refl d m
  | cons op ops ih =>
    apply SameOutside.trans _ (ih h.2)
    intro i hi
    exact (op.lower bank 0).eval_preserves m false i (fun eq => hi (eq ▸ h.1))

end LinftySVP.Layered.Main.Impl.Kit
