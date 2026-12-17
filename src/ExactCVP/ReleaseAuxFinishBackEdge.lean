import ExactCVP.ReleaseAuxFinishEdgeCases

/-! A closed test of execute with a concrete Single. At zero rank and
zero padding there is exactly one arrival per tree. It has no partner,
whatever its route, so the physical body only decrements the pending count.
The real loop executes the body sixteen times and then enters the selector. -/

namespace CVPRelease.AuxFinish

open LinftySVP.Algorithm (Program State Memory run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt RowAt)
open Spec (Basis Coeff)
open ForestLoop (Batch cursor)

namespace Test
open CVP CVP.IntegerAveraging
open GDD.Prob (iidList iidList_zero iidList_succ)
open LinftySVP.Algorithm.Structured (Op)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open FlagImage (Local Stage)
open ForestLoop (AtPC Single)

def singletonBatch : Batch := ⟨0,0,0,1,1,16,273⟩
def sample : Front.Bits 0 → Coeff 0 := fun _ => nilRow

theorem no_hit (layout : Chronology.Layout 1) (side : Fin 1 → Bool) :
    (Chronology.rootPass layout side 1).out = [] := by
  have eq : side = fun _ => side 0 := funext fun j => congrArg side (Subsingleton.elim j 0)
  rw [eq]
  cases side 0 <;> rfl

theorem single_collect : ProjectForest.collect 0 0 [nilRow] = fun _ => [] := by
  funext routes
  cases routes with
  | nil => rfl
  | cons r rs =>
    rw [ProjectForest.collect,List.zip_cons_cons,List.zip_nil_right,Peel.go,Peel.last]
    erw [no_hit]
    rfl

theorem empty_law : ProjectForest.one 0 0 sample = PMF.pure [] := by
  have same : (Poisson.uniform (Front.Bits 0)).map sample = PMF.pure nilRow := PMF.map_const ..
  rw [ProjectForest.one,same]
  change (iidList (PMF.pure nilRow) (0+1)).bind _ = _
  rw [iidList_succ,iidList_zero,PMF.pure_bind,PMF.pure_map,PMF.pure_bind,single_collect]
  exact PMF.map_const ..

def dec : Ops := [.sub r[119] r[119] r[116]]
def visit (pc : ℕ) : Program := fragment ctl (lowered (block dec)) pc
def tiny : Window := ⟨258,273,5,by decide⟩
def charge (pc : ℕ) := tiny.unit (pc+3)

/-- A real returning instruction, checked even for nonempty prior lists
of empty tuples, with arbitrary unrelated memory and machine clocks. -/
theorem concrete (P : Program) (old : Memory) (pc : ℕ) :
    Single P singletonBatch old 0 (charge pc) pc visit (ProjectForest.one 0 0 sample) := by
  erw [empty_law]
  intro left xs s atPC loc
  have r := atPC.2
  have counter := r.control.remaining
  have cap : s.mem 116 = 1 := r.header.limit
  have bound : left+1 ≤ 16 := r.count
  have width : bits ((left : ℤ)+1) ≤ (tiny.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (bound.trans (by decide))
  have safe : safeBlock tiny dec s.mem := by
    simp [dec,safeBlock,safeOp,lower,Op.instruction,operands,memoryAddresses,counter,cap,width]
    decide
  have wr : writesIn {119} dec s.mem := by simp [dec,writesIn,lower,Op.writeAddress]
  have path := ExactRun.ofBlock dec safe wr
  have code : At P s.pc (visit s.pc) := by rw [atPC.1]; exact loc
  obtain ⟨z,seg,same⟩ := TabSelect.segment_exact (L := pc+3) path le_rfl r.live code
    (by rw [atPC.1]; exact le_rfl)
  have paid : Local P s z (charge pc) := by
    have mem : z ∈ (run P 1 s).support := by rw [show run P 1 s = _ from seg.span.run];simp
    have time : z.time ≤ s.time + charge pc := by
      simpa only [dec,List.length_singleton,Nat.mul_one,charge] using seg.span.time
    exact ⟨⟨1,Nat.le_of_add_le_add_left ((PublicCopy.live_ticks mem seg.live).trans time),
      seg.span.run⟩,time,seg.live⟩
  apply Stage.point paid
  have fr (q : ℕ) (ne : q ≠ 119) : z.mem q = s.mem q := seg.actual.frame q (by simpa)
  have cur : cursor z = cursor s := by rw [cursor,cursor,fr 113 (by decide)]
  have remaining : z.mem 119 = (left : ℤ) := by
    rw [same]
    simp [dec,evalBlock,lower,Op.eval,counter,cap]
  have head := r.header
  have hi := r.positive
  have ctrl := r.control
  refine ⟨?_,seg.live,?_,?_,⟨fun q lo _ => fr q (by omega),fun q lo _ => fr q (by omega)⟩,
    ?_,Nat.zero_le _,cur.ge,by rw [cur,Nat.add_zero]⟩
  · rw [seg.pc,atPC.1];rfl
  · rw [cur]
    exact ⟨(fr _ (by decide)).trans head.dim,(fr _ (by decide)).trans head.cols,
      (fr _ (by decide)).trans head.level,(fr _ (by decide)).trans head.arrivals,
      (fr _ (by decide)).trans head.limit,(fr _ (by decide)).trans head.free⟩
  · change AppendRoots.Controller singletonBatch.base left (xs ++ ([] : List singletonBatch.Row)) z.mem
    rw [List.append_nil]
    refine ⟨ctrl.high,(fr _ (by decide)).trans ctrl.stored,(fr _ (by decide)).trans ctrl.ptr,
      remaining,?_⟩
    intro j
    have : 265 ≤ singletonBatch.base := r.high
    exact (fr _ (by omega)).trans (ctrl.words j)
  · rw [cur]
    exact fun q lo => (fr _ (by omega)).trans (r.clean q lo)

noncomputable def start (s : Memory) (pc : ℕ) : State :=
  ⟨pc,(header singletonBatch 273 0 (zeroOld s)).update 119 16,false,11,12⟩

theorem started (s : Memory) (tail : Guest.Clean 273 s) (pc : ℕ) :
    AtPC singletonBatch (zeroOld s) 0 pc singletonBatch.count [] (start s pc) := by
  have cur : cursor (start s pc) = 273 := by simp [start,cursor,header,Finsupp.update_apply]
  have fr (q : ℕ) (hi : 119 < q) : (start s pc).mem q = zeroOld s q := by
    simp only [start,Finsupp.update_apply,ite_eq_right hi.ne']
    exact header_kept _ _ _ _ _ hi
  refine ⟨rfl,rfl,by decide,?_,?_,⟨fun q lo _ => fr q (by omega),
    fun q lo _ => fr q (by omega)⟩,?_,le_rfl,by decide,?_,?_⟩
  · rw [cur]
    constructor <;> norm_num [start,header,Finsupp.update_apply,singletonBatch]
  · apply AppendRoots.Controller.empty <;> norm_num [start,header,Finsupp.update_apply,singletonBatch]
  · rw [cur]
    exact fun q hi => (fr q (by omega)).trans (zeroTail tail q hi)
  · rw [cur]; decide
  · rw [cur]; decide

theorem flattened (n : ℕ) :
    (iidList (PMF.pure ([] : List (Coeff 0))) n).map List.flatten = PMF.pure [] := by
  induction n with
  | zero => rw [iidList_zero,PMF.pure_map];rfl
  | succ n ih =>
    rw [iidList_succ,PMF.pure_bind,PMF.map_comp]
    simpa only [Function.comp_def,List.flatten_cons,List.nil_append] using ih

theorem no_roots : rawLaw (l := singletonBatch.n) singletonBatch.j 0 singletonBatch.count sample =
    PMF.pure [] := by
  change rawLaw 0 0 16 sample = PMF.pure []
  rw [raw_eq,empty_law,flattened]

theorem map_empty {m l : ℕ} (D : Problem m l) {p : PMF (List (Coeff l))} (hp : p = PMF.pure []) :
    p.map (fun rs => (rs,D.select rs)) = PMF.pure ([],[]) := by
  rw [hp,PMF.pure_map]
  rfl

theorem sixteen (s : Memory) (tail : Guest.Clean 273 s) (front back : Program) :
    let pc := front.length
    let P := front ++ (loopProgram visit pc ++ back)
    let a := start s pc
    ∃ μ ν, Repeated P visit singletonBatch zeroProblem (zeroOld s) 0 (charge pc)
        pc 0 0 0 sample a μ ν ∧
      ν.map (readPair 0) = PMF.pure ([],[]) ∧
      ∀ y ∈ ν.support, y.state.pc = pc+489 ∧ y.state.mem 119 = 0 ∧
        y.state.mem 41 = 0 ∧ y.state.mem 218 = 273 ∧ y.state.mem 113 = 273 ∧
        Guest.Clean 273 y.state.mem := by
  intro pc P a
  obtain ⟨μ,ν,e⟩ := execute (D := zeroProblem) (t := singletonBatch) (sample := sample)
    (rep := 0) (w := 0) (W := 0) rfl rfl (fun _ j => Fin.elim0 j) (zeroSaved s)
    (site (loopProgram visit) front back) (concrete P (zeroOld s) pc) (started s tail pc)
  refine ⟨μ,ν,e,e.joint.trans (map_empty zeroProblem no_roots),?_⟩
  · intro y hy
    have d := (e.stage.post y hy).1
    obtain ⟨G,lo,hi,out⟩ := d.actual
    have len : AppendRoots.readback singletonBatch.n y.state.mem = [] := by
      have mem : AppendRoots.readback singletonBatch.n y.state.mem ∈
          (ν.map (fun x => AppendRoots.readback singletonBatch.n x.state.mem)).support :=
        (PMF.mem_support_map_iff ..).mpr ⟨y,hy,rfl⟩
      rw [e.raw.trans no_roots,PMF.mem_support_pure_iff] at mem
      exact mem
    have eq : G = 273 := le_antisymm hi lo
    rw [eq,len] at out
    refine ⟨?_,out.controller.remaining,out.count,out.ptr,out.free,out.tail⟩
    rw [d.pc_eq,ForestLoop.donePC,ForestLoop.endPC,visit,LinftySVP.Algorithm.Structured.fragment_length]
    rfl

#print axioms visit
#print axioms empty_law
#print axioms concrete
#print axioms sixteen
end Test
end CVPRelease.AuxFinish
