import ExactCVP.ReleaseSpineBudgetReplay

/-!
# Exact requests to the finite tape supplier

The supplier pushes its latest length at the head. The log therefore
lists the original call first and then the emitted calls in chronological
frame order. No occurrence of a child table is redrawn.
-/

namespace CVPRelease.SpineBudget

open Spine (Frame Trace)
open SpineLaw (Agreement edges joint History Rows Table top confidence depth marks kernel)
open RecPlan (fair)
open ForestCost (capture Feed)
open CVPBase (gsLengthSq)
open RationalChart (projectOff)

variable {p n d m a : ℕ} {A : Spec.Basis p n} {t : Fin p → ℚ} {q : ℚ}
    {fs back : List (Frame n)} {h : History} {f g : Frame n} {z ys : Table} {zs : Rows n}

def blocks (A : Spec.Basis p n) (t : Fin p → ℚ) (back : List (Frame n)) (h : History) :=
  ((edges back).reverse.zip h.tail).map fun e => auxTape A t e.1.2 e.2

def log (eq : 15*d+m = n) (A : Spec.Basis p n) (t : Fin p → ℚ) (q : ℚ)
    (back : List (Frame n)) (h : History) :=
  rootTape eq A t q (top h) :: blocks A t back h

theorem log_sum (eq : 15*d+m = n) (A : Spec.Basis p n) (t : Fin p → ℚ) (q : ℚ)
    (back : List (Frame n)) (h : History) :
    (log eq A t q back h).sum = requestBits eq A t q back h := by
  rw [log, List.sum_cons, requestBits, auxBits, ForestCost.total_eq, Nat.add_comm]
  rfl

theorem log_length (law : Agreement A t q (confidence n) back)
    (eq : 15*d+m = n) (mem : h ∈ (joint fair A t (confidence n) back).support) :
    (log eq A t q back h).length = back.length := by
  rw [log,List.length_cons,blocks,List.length_map,List.length_zip,List.length_reverse,
    List.length_tail,(law.shape mem).1,SpineLaw.edges_length,min_self]
  exact (SpineLaw.edges_length back) ▸ (count law).1

theorem blocks_step (A : Spec.Basis p n) (t : Fin p → ℚ) (f g : Frame n)
    (fs : List (Frame n)) (y z : Table) (h : History) :
    blocks A t (f :: g :: fs).reverse (y :: z :: h) =
      auxTape A t g z :: blocks A t (g :: fs).reverse (z :: h) := by
  rw [blocks,edge_step,List.reverse_append]
  rfl

/-- Deterministic continuation on the exact block of a single emission. -/
def draw (A : Spec.Basis p n) (t : Fin p → ℚ) (f g : Frame n) (z : Table)
    (x : Front.Bits (auxTape A t g z)) : Table :=
  let B := Projector.image A g.start
  let y := projectOff A g.start t
  let r := marks B y g.variance n g.result z
  SpineLaw.erase (TableRows.buildAt B y (SpineLaw.goalSq f) n (depth n g.result.index)
    (Regime.pad n) (confidence n) r.sample x)

theorem kernel_draw (A : Spec.Basis p n) (t : Fin p → ℚ) (f g : Frame n) (z : Table) :
    kernel fair A t (confidence n) f g z =
      (fair (auxTape A t g z)).map (draw A t f g z) := by
  simp only [kernel,SpineLaw.recorded,SpineLaw.issue,PMF.monad_map_eq_map,PMF.map_comp]
  rfl

theorem joint_capture_step (A : Spec.Basis p n) (t : Fin p → ℚ) (f g : Frame n)
    (fs : List (Frame n)) (s : Feed) :
    joint capture A t (confidence n) (f :: g :: fs).reverse s =
      let obs := joint capture A t (confidence n) (g :: fs).reverse s
      let chunk := capture (auxTape A t g (top obs.1)) obs.2
      (draw A t f g (top obs.1) chunk.1 :: obs.1, chunk.2) := by
  rw [SpineLaw.joint_step]
  rfl

theorem joint_capture (tr : Trace (gsLengthSq A) n fs) (t : Fin p → ℚ)
    (tape : List Bool) (prior : List ℕ) :
    let obs := joint capture A t (confidence n) fs.reverse (tape,prior)
    obs.1 ∈ (joint fair A t (confidence n) fs.reverse).support ∧
    obs.2 = (tape.drop (auxBits A t fs.reverse obs.1), blocks A t fs.reverse obs.1 ++ prior) := by
  induction tr with
  | last => exact ⟨(PMF.mem_support_pure_iff ..).mpr rfl,rfl⟩
  | @more f g gs _ _ tr ih =>
    let old := joint capture A t (confidence n) (g :: gs).reverse (tape,prior)
    let k := auxTape A t g (top old.1)
    let x := (capture k old.2).1
    let y := draw A t f g (top old.1) x
    obtain ⟨mem,state⟩ := ih
    have ne : old.1 ≠ [] := by
      have last : old.1.getLast? = some SpineLaw.terminal := (SpineLaw.joint_shape tr mem).2
      intro empty
      rw [empty] at last
      contradiction
    rw [joint_capture_step]
    constructor
    · rw [SpineLaw.joint_bind,PMF.mem_support_bind_iff]
      refine ⟨old.1,mem,(PMF.mem_support_map_iff ..).mpr ⟨y,?_,rfl⟩⟩
      rw [kernel_draw]
      exact (PMF.mem_support_map_iff ..).mpr ⟨x,TableRows.uniform_mem _,rfl⟩
    · change (old.2.1.drop k,k :: old.2.2) =
        (tape.drop (auxBits A t (f :: g :: gs).reverse (y :: old.1)),
          blocks A t (f :: g :: gs).reverse (y :: old.1) ++ prior)
      change old.2 = (tape.drop (auxBits A t (g :: gs).reverse old.1),
        blocks A t (g :: gs).reverse old.1 ++ prior) at state
      rw [state]
      unfold k
      cases e : old.1 with
      | nil => exact (ne e).elim
      | cons z rest =>
        rw [auxBits_step,blocks_step]
        simp only [List.drop_drop,List.cons_append,top,List.headD_cons,Nat.add_comm]

/-- Realize an arbitrary supported backward history with no padding.
The witness works for every suffix of future bits and every old log. -/
theorem joint_replay (tr : Trace (gsLengthSq A) n fs)
    (mem : h ∈ (joint fair A t (confidence n) fs.reverse).support) :
    ∃ tape : List Bool, tape.length = auxBits A t fs.reverse h ∧
      ∀ tail prior, joint capture A t (confidence n) fs.reverse (tape ++ tail,prior) =
        (h,tail,blocks A t fs.reverse h ++ prior) := by
  induction tr generalizing h with
  | last =>
    obtain rfl : h = [SpineLaw.terminal] := (PMF.mem_support_pure_iff ..).mp mem
    exact ⟨[],rfl,fun _ _ => rfl⟩
  | @more f g gs _ _ tr ih =>
    rw [SpineLaw.joint_bind,PMF.mem_support_bind_iff] at mem
    obtain ⟨old,ho,out⟩ := mem
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp out
    cases old with
    | nil => have := (SpineLaw.joint_shape tr ho).2; contradiction
    | cons z rest =>
      obtain ⟨tape,len,run⟩ := ih ho
      rw [kernel_draw] at hy
      obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
      refine ⟨tape ++ List.ofFn x,?_,?_⟩
      · rw [List.length_append,List.length_ofFn,len,auxBits_step,Nat.add_comm]
        rfl
      · intro tail prior
        rw [List.append_assoc,joint_capture_step,run,blocks_step]
        dsimp only
        rw [ForestCost.capture_append]
        rfl

theorem request_capture (law : Agreement A t q (confidence n) back)
    (eq : 15*d+m = n) (a : ℕ) (tape : List Bool) (prior : List ℕ) :
    let obs := request capture eq A t q a back (tape,prior)
    obs.1 ∈ (request fair eq A t q a back).support ∧
      obs.2 = (tape.drop (requestBits eq A t q back obs.1.1),log eq A t q back obs.1.1 ++ prior) := by
  have aux := joint_capture law.trace t tape prior
  rw [List.reverse_reverse] at aux
  let old := joint capture A t (confidence n) back (tape,prior)
  let K := rootTape eq A t q (top old.1)
  obtain ⟨run,act⟩ := root_tape eq A t q a (top old.1)
  have state : old.2 = (tape.drop (auxBits A t back old.1),blocks A t back old.1 ++ prior) := aux.2
  let result := root capture eq A t q a (top old.1) old.2
  change (old.1,result.1) ∈ (request fair eq A t q a back).support ∧
    result.2 = (tape.drop (requestBits eq A t q back old.1),log eq A t q back old.1 ++ prior)
  rw [request_iff]
  refine ⟨⟨aux.1,?_⟩,?_⟩
  · unfold result
    rw [act _ capture,act _ fair]
    exact (PMF.mem_support_map_iff ..).mpr ⟨(capture K old.2).1,TableRows.uniform_mem _,rfl⟩
  · unfold result
    rw [act _ capture]
    change (old.2.1.drop K,K :: old.2.2) = _
    rw [state]
    simp only [requestBits,log,List.drop_drop,List.cons_append,K]

theorem request_replay (law : Agreement A t q (confidence n) back)
    {eq : 15*d+m = n} (mem : (h,zs) ∈ (request fair eq A t q a back).support) :
    ∃ tape : List Bool, tape.length = requestBits eq A t q back h ∧
      ∀ tail prior, request capture eq A t q a back (tape ++ tail,prior) =
        ((h,zs),tail,log eq A t q back h ++ prior) := by
  obtain ⟨hm,hz⟩ := (request_iff eq).mp mem
  rw [← List.reverse_reverse back] at hm
  have replay := joint_replay law.trace hm
  rw [List.reverse_reverse] at replay
  obtain ⟨tape,len,run⟩ := replay
  obtain ⟨finish,act⟩ := root_tape eq A t q a (top h)
  rw [act _ fair] at hz
  obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  refine ⟨tape ++ List.ofFn x,?_,?_⟩
  · rw [List.length_append,List.length_ofFn,len,requestBits]
  · intro tail prior
    rw [List.append_assoc]
    let obs := joint capture A t (confidence n) back (tape ++ (List.ofFn x ++ tail),prior)
    change ((obs.1,(root capture eq A t q a (top obs.1) obs.2).1),
      (root capture eq A t q a (top obs.1) obs.2).2) = _
    unfold obs
    rw [run]
    dsimp only
    rw [act _ capture]
    change ((h,finish (capture _ _).1),(capture _ _).2) = _
    rw [ForestCost.capture_append]
    rfl

end CVPRelease.SpineBudget
