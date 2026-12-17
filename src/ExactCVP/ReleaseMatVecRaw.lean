import ExactCVP.ReleaseMatVecLoop

/-! # Returning executions and their exact indirect accesses -/

namespace CVPRelease.MatVec

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge
open scoped Matrix

open Chunks (Access indirect)

variable {W : Window} {s u : Memory} {p q r m n w : ℕ} {a : ℤ}
  {D : Mat m n} {x : Vec n} {b ok : Bool}

def schedule (p q r : ℕ) (a : ℤ) (D : Mat m n) (x : Vec n) : Log :=
  [none, none, none, none, none] ++ loopLog (rowLog p q r a D x) m le_rfl

theorem schedule_length (p q r : ℕ) (a : ℤ) (D : Mat m n) (x : Vec n) :
    (schedule p q r a D x).length = ticks m n := by
  rw [schedule, List.length_append, loopLog_length (rowLog_length p q r a D x)]
  rfl

/-- Use dimension d throughout the proof of the body. Its equality to the
installed count comes from reading the acceptance bit in the entry block. -/
theorem kernel_exact {d : ℕ} {B : Mat m d} {v : Vec d}
    (lay : Layout W p q r m n) (args : Args p q r m n a ok s)
    (eff : (if ok then n else 0) = d) (shape : Layout W p q r m d)
    (data : TableAt s p B) (vec : RowAt s q v)
    (hd : FitsTable w B) (hx : Fits w v) (ha : bits (factor b a) ≤ w+1)
    (hw : 3*w ≤ W.width) :
    ∃ u, ExactRun W (kernel b) s u (ticks m d) (writes r m) ∧
      RowAt u r (product (factor b a) B v) ∧
      Observed (kernel b) s (schedule p q r (factor b a) B v) := by
  have wide := lay.width hw
  unfold outWidth at wide
  obtain ⟨u, init, live, count, ptr, scalar⟩ := start_exact lay args b (by omega)
  have pre := init.enlarge (show scratch ⊆ writes r m from Finset.subset_union_left)
  obtain ⟨data', vec'⟩ := shape.sources data vec pre.frame
  have keep := (lay.preserved pre.frame).1
  rw [eff] at count
  have ready : Ready p q r (factor b a) B v u :=
    ⟨(keep 212 (by decide) (by decide)).trans args.matrix, ptr,
     (keep 214 (by decide) (by decide)).trans args.dest, count, scalar, data', vec'⟩
  obtain ⟨z, path, out, log⟩ := rows_exact shape ready live hd hx ha hw
  have first : Observed (block (startOps b)) s [none, none, none, none, none] := by
    apply Observed.ops _ (by cases b <;> simp [startOps, Named.Op.lower])
    cases b <;> rfl
  exact ⟨z, pre.seq (path.enlarge (loop_sub r m)), out, first.seq init rfl log⟩

/-- Read the matrix and reply only on an accepted invocation. -/
structure Inputs (p q w : ℕ) (D : Mat m n) (x : Vec n) (s : Memory) : Prop where
  data : TableAt s p D
  vec : RowAt s q x
  matrixBits : FitsTable w D
  vectorBits : Fits w x

theorem raw_exact (lay : Layout W p q r m n) (args : Args p q r m n a true s)
    (h : Inputs p q w D x s) (ha : bits a ≤ w) (hw : 3*w ≤ W.width) :
    ∃ u, ExactRun W rawText s u (ticks m n) (writes r m) ∧ RowAt u r (product a D x) ∧
      Observed rawText s (schedule p q r a D x) :=
  kernel_exact lay args rfl lay h.data h.vec h.matrixBits h.vectorBits (factor_bits true ha) hw

/-- Unscaled true matrix multiplication. Cell 215 can have arbitrary size. -/
theorem image_exact (lay : Layout W p q r m n) (args : Args p q r m n a true s)
    (h : Inputs p q w D x s) (hw : 3*w ≤ W.width) :
    ∃ u, ExactRun W imageText s u (ticks m n) (writes r m) ∧ RowAt u r (D *ᵥ x) ∧
      Observed imageText s (schedule p q r 1 D x) := by
  have one : bits (factor false a) ≤ w+1 := by
    change bits (1 : ℤ) ≤ w+1
    rw [show bits (1 : ℤ) = 1 by decide]
    omega
  obtain ⟨u, path, out, log⟩ := kernel_exact lay args rfl lay h.data h.vec h.matrixBits
    h.vectorBits one hw
  exact ⟨u, path, fun i => by simpa [factor, product] using out i, log⟩

/-- No resident matrix or reply and no bound on any of their words is
needed on rejection. The actual count is independent of the column count. -/
theorem reject_exact (lay : Layout W p q r m n) (args : Args p q r m n a false s)
    (ha : bits (factor b a) ≤ w+1) (hw : 3*w ≤ W.width) :
    ∃ u, ExactRun W (kernel b) s u (ticks m 0) (writes r m) ∧ RowAt u r (0 : Vec m) ∧
      Observed (kernel b) s (schedule p q r (factor b a) (0 : Mat m 0) 0) := by
  obtain ⟨u, path, out, log⟩ := kernel_exact (B := (0 : Mat m 0)) (v := 0)
    lay args rfl lay.empty (fun _ j => Fin.elim0 j) (fun j => Fin.elim0 j)
    (fun _ j => Fin.elim0 j) (fun j => Fin.elim0 j) ha hw
  exact ⟨u, path, fun i => by simpa [product] using out i, log⟩

def answer (ok : Bool) (a : ℤ) (D : Mat m n) (x : Vec n) : Vec m :=
  if ok then product a D x else 0

theorem raw_path (lay : Layout W p q r m n) (args : Args p q r m n a ok s)
    (input : ok = true → Inputs p q w D x s) (ha : bits a ≤ w) (hw : 3*w ≤ W.width) :
    ∃ u, ExactRun W rawText s u (ticks m (if ok then n else 0)) (writes r m) ∧
      RowAt u r (answer ok a D x) := by
  cases ok
  · obtain ⟨u, path, out, _⟩ := reject_exact lay args (factor_bits true ha) hw
    exact ⟨u, path, out⟩
  · obtain ⟨u, path, out, _⟩ := raw_exact lay args (input rfl) ha hw
    exact ⟨u, path, out⟩

theorem raw_run (lay : Layout W p q r m n) (args : Args p q r m n a ok s)
    (input : ok = true → Inputs p q w D x s) (ha : bits a ≤ w) (hw : 3*w ≤ W.width) :
    Runs W rawText s (ticks m (if ok then n else 0)) (writes r m)
      (fun u => RowAt u r (answer ok a D x)) := by
  obtain ⟨_, path, out⟩ := raw_path lay args input ha hw
  exact path.runs out

theorem image_run (lay : Layout W p q r m n) (args : Args p q r m n a true s)
    (h : Inputs p q w D x s) (hw : 3*w ≤ W.width) :
    Runs W imageText s (ticks m n) (writes r m) (fun u => RowAt u r (D *ᵥ x)) := by
  obtain ⟨_, path, out, _⟩ := image_exact lay args h hw
  exact path.runs out

/-- The actual fetched opcode can only make a zero store or no indirect access. -/
def ZeroStore (r m : ℕ) (e : Option Access) : Prop :=
  e = none ∨ ∃ i : Fin m, e = some (.write (r+i.val) 0)

theorem empty_accesses (p q r m : ℕ) (a : ℤ) :
    ∀ e ∈ schedule p q r a (0 : Mat m 0) 0, ZeroStore r m e := by
  have noneOk : ZeroStore r m none := .inl rfl
  rw [schedule, List.forall_mem_append]
  refine ⟨by simp [noneOk], loopLog_all noneOk ?_ _ _⟩
  intro i
  have put : ZeroStore r m (some (.write (r+i.val) 0)) := .inr ⟨i, rfl⟩
  simp [rowLog, dotLog, loopLog, product, noneOk, put]

theorem reject_no_load (lay : Layout W p q r m n) (args : Args p q r m n a false s)
    (ha : bits (factor b a) ≤ w+1) (hw : 3*w ≤ W.width)
    (P : Program) (t : State) (hm : t.mem = s) (live : t.halted = false)
    (code : At P t.pc (fragment ctl (lowered (kernel b)) t.pc)) :
    ∀ k < ticks m 0, ∀ v ∈ (run P k t).support, ZeroStore r m (indirect v.mem P[v.pc]?) := by
  obtain ⟨_, _, _, log⟩ := reject_exact lay args ha hw
  intro k hk v hv
  have len : k < (schedule p q r (factor b a) (0 : Mat m 0) 0).length := by
    rw [schedule_length]
    exact hk
  rw [log P t hm live code k len v hv]
  exact empty_accesses _ _ _ _ _ _ (List.getElem_mem len)

#print axioms raw_run
#print axioms image_run
#print axioms reject_no_load

end CVPRelease.MatVec
