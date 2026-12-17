import ExactCVP.ReleaseTreeHeadCacheCost

/-! # Complete opcode paths, including the actual number of coin instructions -/

namespace CVPRelease.TreeHead

open LinftySVP.Algorithm (Memory State Program bits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber
open EndLeaf (Request)

open LinftySVP.Algorithm (Instr instructionCost)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open MatrixDraw (Uses Path flipCost)

variable {d r D c : ℕ} {a : Args} {q : Request d r D c} {M : Maps (15*d) r}
    {m u v : Memory} {P : Program} {s t z : State}
variable {w y : State} {j : ℕ} {out mid before ports ret : Maps (15*d) r → State}
    {lengths : Maps (15*d) r → ℕ}

variable {n l k b : ℕ} {E F : Finset ℕ}

/-- A path certificate for a single arm of a stopped computation.
All sums, all frames and both endpoints use these very same states. -/
def Trace (P : Program) (s z : State) (k n : ℕ) (E : Finset ℕ) : Prop :=
  ∃ states ops, Path P s k states ops ∧ states k = z ∧
    z.time = s.time + ∑ i ∈ Finset.range k, instructionCost (states i).mem (ops i) ∧
    ∑ i ∈ Finset.range k, flipCost (ops i) = n ∧
    ∀ i ≤ k, SameOutside E s.mem (states i).mem

theorem trace_of_run (runZ : run P k s = PMF.pure z) (live : z.halted = false)
    (wr : WritePrefix P s k E) (clean : Uses P s k 0) : Trace P s z k 0 E := by
  obtain ⟨xs,h,len,paid⟩ := RouteKeysRAM.paid_of_run runZ live
  obtain ⟨u,op,path,last,eq⟩ := MatrixDraw.path_of_charges h
  rw [len] at path last eq
  exact ⟨u,op,path,last,paid.trans (congrArg (s.time + ·) eq.symm),clean _ _ path,
    fun i hi => wr.frame i hi _ (path.support hi)⟩

private def splice {α : Type} (k : ℕ) (f g : ℕ → α) (i : ℕ) :=
  if i < k then f i else g (i-k)

theorem Trace.join (left : Trace P s t k n E) (right : Trace P t z j l F) :
    Trace P s z (k+j) (n+l) (E ∪ F) := by
  obtain ⟨x,a₁,p,hx,tx,cx,fx⟩ := left
  obtain ⟨y,a₂,q,hy,ty,cy,fy⟩ := right
  let u := splice k x y
  let op := splice k a₁ a₂
  have fst (i : ℕ) (hi : i ≤ k) : u i = x i := by
    rcases lt_or_eq_of_le hi with lt|rfl
    · exact ite_eq_left lt
    · simp [u,splice,hx,q.start]
  have fstOp (i : ℕ) (hi : i < k) : op i = a₁ i := ite_eq_left hi
  have snd (i : ℕ) : u (k+i) = y i := by simp [u,splice]
  have sndOp (i : ℕ) : op (k+i) = a₂ i := by simp [op,splice]
  have step (i : ℕ) (hi : i < k+j) : (u i).halted = false ∧
      P[(u i).pc]? = some (op i) ∧ u (i+1) ∈ (LinftySVP.Algorithm.step P (u i)).support := by
    by_cases lt : i < k
    · rw [fst i lt.le,fstOp i lt,fst (i+1) lt]
      exact ⟨p.live i lt,p.fetch i lt,p.follow i lt⟩
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lt)
      rw [snd,sndOp,Nat.add_assoc,snd]
      have h := Nat.lt_of_add_lt_add_left hi
      exact ⟨q.live r h,q.fetch r h,q.follow r h⟩
  have total (cost : State → Instr → ℕ) :
      ∑ i ∈ Finset.range (k+j), cost (u i) (op i) =
        (∑ i ∈ Finset.range k, cost (x i) (a₁ i)) + ∑ i ∈ Finset.range j, cost (y i) (a₂ i) := by
    rw [Finset.sum_range_add]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro i hi
      have h := Finset.mem_range.mp hi
      rw [fst i h.le,fstOp i h]
    · simp only [snd,sndOp]
  refine ⟨u,op,⟨(fst _ (Nat.zero_le _)).trans p.start,fun i hi => (step i hi).1,
    fun i hi => (step i hi).2.1,fun i hi => (step i hi).2.2⟩,(snd j).trans hy,?_,?_,?_⟩
  · rw [total (fun v i => instructionCost v.mem i),ty,tx,Nat.add_assoc]
  · rw [total (fun _ i => flipCost i),cx,cy]
  · intro i hi
    by_cases le : i ≤ k
    · rw [fst i le]
      exact fun l hl => fx i le l (fun mem => hl (Finset.mem_union_left _ mem))
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : k ≤ i)
      rw [snd]
      have endF := fx k le_rfl
      rw [hx] at endF
      exact endF.union_trans (fy r (by omega))

theorem copy_trace {os : Ops} (r : ScheduleRAM.Return P os b k E s z)
    (clean : coinFree (lowered (block os)) = true) : Trace P s z k 0 E :=
  trace_of_run r.run_eq r.live r.prefix_writes
    (Uses.of_steps clean (r.checked.exactRun r.len).steps r.start r.site r.run_eq)

theorem ports_trace {base : LeafPorts.Bases} (e : LeafPorts.Execution q base k P s z) :
    Trace P s z (LeafPorts.ticks (LeafPorts.mass q)) 0 LeafPorts.writes :=
  trace_of_run e.call.paid.returned e.call.paid.live e.call.paid.stores
    (Uses.of_steps LeafPorts.clean e.call.paid.steps e.call.paid.start
      e.call.paid.atPC e.call.paid.returned)

theorem Start.trace (e : Start a q P s t out) (M : Maps (15*d) r) :
    Trace P t (out M) (MatrixDraw.ticks (a.draw d r)) (15*d*r)
      (MatrixDraw.writes (a.draw d r)) := by
  obtain ⟨x,op,path,last,clock,coins⟩ := e.draw.charged M
  exact ⟨x,op,path,last,clock,coins,fun i hi =>
    e.draw.written.frame i hi _ (path.support hi)⟩

theorem Execution.trace (e : Execution a q P s t out mid ret) (M : Maps (15*d) r) :
    Trace P s (ret M) (ticks a q) (15*d*r) (writes (a.draw d r)) := by
  have tr := (copy_trace e.copy rfl).join ((e.toStart.trace M).join
    ((copy_trace (e.second M) rfl).join (ports_trace (e.ports M))))
  rw [Nat.zero_add] at tr
  exact tr

theorem Cached.Execution.trace
    (e : Cached.Execution a q P s t out mid before ports ret lengths) (M : Maps (15*d) r) :
    Trace P s (ret M) (Cached.ticks a q (lengths M)) (15*d*r) (Cached.writes a d r c) := by
  have row := e.scan M
  obtain ⟨phys,wr,_⟩ := row.placed P (e.placed M)
  have scan := trace_of_run phys row.live wr
    (Uses.of_steps ShearRAM.batch_clean row.steps (e.setup M).live (e.placed M) phys)
  have tr := (copy_trace e.copy rfl).join ((e.toStart.trace M).join
    ((copy_trace (e.second M) rfl).join ((copy_trace (e.setup M) rfl).join
      (scan.join (ports_trace (e.leaf M))))))
  rw [Nat.zero_add] at tr
  exact tr

#print axioms Trace.join
#print axioms Execution.trace
#print axioms Cached.Execution.trace
end CVPRelease.TreeHead
