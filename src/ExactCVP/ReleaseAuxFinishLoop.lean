import ExactCVP.ReleaseAuxFinishLaw

/-! The one installed back edge followed immediately by the deterministic
continuation. The two physical readbacks are coupled on the same state. -/

namespace CVPRelease.AuxFinish

open LinftySVP.Algorithm (Program State Memory run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt RowAt)
open Spec (Basis Coeff)
open ForestLoop (Batch cursor)

open CVP CVP.IntegerAveraging
open ForestLoop (Kernel AtPC donePC Single)
open Front (Bits)
open GDD.Prob (iidList)

open FlagImage (Stage)
open CVPRelease.Flow (Exit)
open TabAllocate (capacity)

def loopProgram (body : Kernel) (pc : ℕ) : Program :=
  ForestLoop.code body pc ++ program (donePC body pc)

theorem loop_length (body : Kernel) (pc : ℕ) :
    pc + (loopProgram body pc).length = donePC body pc + 485 := by
  rw [loopProgram,List.length_append,program_length,← Nat.add_assoc,ForestLoop.length]

def completionCost (t : Batch) (step pc m w : ℕ) :=
  clock (t.last step) pc m t.n t.slots w

def loopCost (t : Batch) (step unit pc m w : ℕ) (body : Kernel) :=
  let guard := 9 + TabSelect.digits (pc+2) + TabSelect.digits t.count
  let jump := fun dest => 9 + TabSelect.digits dest + TabSelect.digits (t.last step)
  t.count*(guard + (unit + jump pc)) + (guard + jump (donePC body pc)) +
    completionCost t step (donePC body pc) m w

theorem loopCost_eq (t : Batch) (step unit pc m w : ℕ) (body : Kernel) :
    loopCost t step unit pc m w body =
      ForestLoop.cost t step unit pc body + completionCost t step (donePC body pc) m w := by
  simp only [loopCost,TabSelect.digits_eq]
  rfl

/-- Additive increase above the start of the raw reservation. -/
def growth (t : Batch) (step : ℕ) :=
  t.slots*t.n + t.count*step + capacity t.slots t.n

variable {m B w rep W pc step unit : ℕ} {t : Batch} {D : Problem m t.n} {P : Program}
  {s a b z : State} {old : Memory} {body : Kernel} {sample : Bits B → t.Row}
  {xs zs : List t.Row} {j : ℕ}

/-- State-only downstream interface. The actual raw list remains available,
with an exact output table and a clean tail at the new cursor. -/
structure Done (t : Batch) (D : Problem m t.n) (old : Memory) (step pc : ℕ)
    (zs : List t.Row) (z : State) : Prop where
  pc_eq : z.pc = pc
  live : z.halted = false
  kept : Kept t.base old z.mem
  saved : D.Saved (t.base-8) z.mem
  count : z.mem 41 = (zs.length : ℤ)
  read : TrimRAM.readRows t.n z.mem = zs
  cells : TableAt z.mem (z.mem 218).toNat zs.get
  free : z.mem 113 = (cursor z : ℤ)
  clean : Guest.Clean (cursor z) z.mem
  limit : cursor z ≤ t.base + growth t step
  ordered : zs = D.select (AppendRoots.readback t.n z.mem)
  actual : ∃ G, t.start ≤ G ∧ G ≤ t.last step ∧
    D.Handoff t.base G (AppendRoots.readback t.n z.mem) z.mem

theorem Execution.done (e : Execution P t D xs a b z j)
    (r : ForestLoop.Ready t old step 0 xs a) (record : D.Saved (t.base-8) old)
    (entry : a.pc = pc) : Done t D old step (pc+485) (D.select xs) z := by
  have out := e.result
  have eq := (e.end_bound r).1
  refine ⟨e.pc.trans (congrArg (· + 485) entry),e.path.live,e.kept r,e.metadata r record,
    out.count,out.read,?_,?_,?_,(e.end_bound r).2,?_,cursor a,r.low,r.upper,?_⟩
  · rw [out.ptr,Int.toNat_natCast]
    exact out.cells
  · rw [eq]; exact out.free
  · rw [eq]; exact out.tail
  · rw [out.controller.read]
  · rw [out.controller.read]; exact out

/-- Each output exit records the exact duration of the deterministic
continuation in addition to the physical earlier exit. -/
structure Linked (P : Program) (t : Batch) (D : Problem m t.n)
    (x y : Exit (List t.Row)) : Prop where
  value : y.value = D.select x.value
  path : ∃ b j, y.ticks = x.ticks + (24+j) ∧ Execution P t D x.value x.state b y.state j

theorem Linked.read {x y : Exit (List t.Row)} (h : Linked P t D x y) :
    AppendRoots.readback t.n y.state.mem = x.value ∧
    TrimRAM.readRows t.n y.state.mem = D.select x.value := by
  obtain ⟨_,_,_,e⟩ := h.path
  exact ⟨e.result.controller.read,e.result.read⟩

def readPair (l : ℕ) (y : Exit (List (Coeff l))) :=
  (AppendRoots.readback l y.state.mem, TrimRAM.readRows l y.state.mem)

/-- The raw stage and the selected stage have the same physical entry.
The law of the pair rules out changing the input list between the stages. -/
structure Coupled (P : Program) (body : Kernel) (t : Batch) (D : Problem m t.n)
    (old : Memory) (step unit pc W : ℕ) (p q : PMF (List t.Row)) (s : State)
    (μ ν : PMF (Exit (List t.Row))) : Prop where
  depth : t.d = 0
  loop : Stage P s (ForestLoop.cost t step unit pc body) p
    (AtPC t old step (donePC body pc) 0) μ
  roots : μ.map (fun x => AppendRoots.readback t.n x.state.mem) = p
  widths : ∀ x ∈ μ.support, (∀ r ∈ x.value, ∀ i, (r i).natAbs.size ≤ W) ∧
    D.width x.value ≤ commonWidth D W
  stage : Stage P s (loopCost t step unit pc m (commonWidth D W) body)
    q (Done t D old step (donePC body pc+485)) ν
  link : ∀ y ∈ ν.support, ∃ x ∈ μ.support, Linked P t D x y
  joint : ν.map (readPair t.n) =
    p.map (fun rs => (rs,D.select rs))
  raw : ν.map (fun y => AppendRoots.readback t.n y.state.mem) = p
  selected : ν.map (fun y => TrimRAM.readRows t.n y.state.mem) = q

/-- Any kernel law may be postcomposed, including a zero repetition count.
The width assumption is on supported outputs only. -/
theorem execute_any {p : PMF (List t.Row)} (depth : t.d = 0)
    (fit : ∀ rs ∈ ((iidList p t.count).map List.flatten).support,
      ∀ r ∈ rs, ∀ i, (r i).natAbs.size ≤ W)
    (record : D.Saved (t.base-8) old) (site : At P pc (loopProgram body pc))
    (single : Single P t old step unit pc body p)
    (entry : AtPC t old step pc t.count [] s) :
    let raw := (iidList p t.count).map List.flatten
    ∃ μ ν, Coupled P body t D old step unit pc W raw (raw.map D.select) s μ ν := by
  dsimp only
  unfold loopProgram at site
  have suffix := site.right
  rw [ForestLoop.length] at suffix
  obtain ⟨μ,loop,roots⟩ := ForestLoop.execute site.left single entry
  have mem (x : Exit (List t.Row)) (hx : x ∈ μ.support) :
      x.value ∈ ((iidList p t.count).map List.flatten).support := by
    rw [← loop.law]
    exact (PMF.mem_support_map_iff ..).mpr ⟨x,hx,rfl⟩
  have widths (x : Exit (List t.Row)) (hx : x ∈ μ.support) :=
    And.intro (fit _ (mem x hx)) (width_of_roots D (fit _ (mem x hx)))
  let C := completionCost t step (donePC body pc) m (commonWidth D W)
  obtain ⟨ν,stage,links,laws⟩ := continue_stage (C := C) loop D.select
    (Done t D old step (donePC body pc+485)) (Linked P t D) (by
      intro x hx ready
      have loc : At P x.state.pc (program x.state.pc) := by rw [ready.1]; exact suffix
      obtain ⟨b,z,j,e⟩ := placed ready.2 record loc
      have paid := e.paid_within ready.2 (widths x hx).2
      rw [ready.1] at paid
      have ticks := e.ticks_le.trans
        (clock_mono x.state.pc m t.n ready.2.upper (count_le ready.2) (widths x hx).2)
      rw [ready.1] at ticks
      exact ⟨z,24+j,ticks,e.path.path,paid.time,e.done ready.2 record ready.1,
        rfl,b,j,rfl,e⟩)
  refine ⟨μ,ν,depth,loop,roots,widths,?_,links,?_,?_,?_⟩
  · rw [loopCost_eq]; exact stage
  · exact laws _ _ _ fun _ _ _ h => Prod.ext h.read.1 h.read.2
  · simpa only [PMF.map_id] using laws _ (fun y => AppendRoots.readback t.n y.state.mem)
      id (fun _ _ _ h => h.read.1)
  · exact laws _ _ _ fun _ _ _ h => h.read.2

/-- For an auxiliary tree the needed bound follows from its reader.
The raw law is now the physical finite-tape law at an arbitrary count. -/
theorem execute_raw (depth : t.d = 0)
    (hs : ∀ seed, Edge.Fits W (sample seed)) (record : D.Saved (t.base-8) old)
    (site : At P pc (loopProgram body pc))
    (single : Single P t old step unit pc body (ProjectForest.one t.j w sample))
    (entry : AtPC t old step pc t.count [] s) :
    let raw := rawLaw t.j w t.count sample
    ∃ μ ν, Coupled P body t D old step unit pc W raw (raw.map D.select) s μ ν := by
  dsimp only
  rw [raw_eq]
  refine execute_any depth ?_ record site single entry
  rw [← raw_eq]
  exact fun _ mem => supported_roots hs mem

abbrev Repeated (P : Program) (body : Kernel) (t : Batch) (D : Problem m t.n)
    (old : Memory) (step unit pc w rep W : ℕ) (sample : Bits B → t.Row) (s : State)
    (μ ν : PMF (Exit (List t.Row))) : Prop :=
  Coupled P body t D old step unit pc W (rawLaw t.j w t.count sample)
    (buildLaw D t.j w rep sample) s μ ν

/-- Any concrete implementation of one projection tree at this very
placement suffices. The caller supplies no hypothesis about the output
of the loop, its length, its sortedness or the state at the allocator. -/
theorem execute (depth : t.d = 0) (count : t.count = Cover.repetitions t.n w rep)
    (hs : ∀ seed, Edge.Fits W (sample seed)) (record : D.Saved (t.base-8) old)
    (site : At P pc (loopProgram body pc))
    (single : Single P t old step unit pc body (ProjectForest.one t.j w sample))
    (entry : AtPC t old step pc t.count [] s) :
    ∃ μ ν, Repeated P body t D old step unit pc w rep W sample s μ ν := by
  unfold Repeated
  rw [← build_eq count]
  exact execute_raw depth hs record site single entry

#print axioms loopProgram
#print axioms loopCost
#print axioms growth
#print axioms Execution.done
#print axioms execute_any
#print axioms execute_raw
#print axioms execute
end CVPRelease.AuxFinish
