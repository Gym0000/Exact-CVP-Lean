import ExactCVP.ReleaseGroupGateJoint

/-! # Joint readback from the live registers after grouping -/

namespace CVPRelease.GroupGate

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Coeff)
open Edge (TableAt RowAt ExactRun)
open GroupBuild (Below)
open TileRows (hashPairs chosen)
open FlexBucket (emitted pairedIDs)

open Spec (Basis)
open Pilot.R.Check (positions)

variable {m n : ℕ} {D : Data m n} {a : D.Draw} {P : Program} {s y z : State} {i k w : ℕ}

structure View (u n : ℕ) where
  draw : BucketDraw.Sample u n
  count : ℕ
  base : ℕ
  emitted : Bool
  reject : Bool
  balance : ℤ
  ids : List (ℕ × ℕ)
  raw : List (Twice.Pair n)
  groups : Option ℕ
  next : ℕ

/-- The old descriptors 206 and 207 are scratch for the builder. The
original tape is still at the pointer in 104. A failed gate has no group
count and uses only the copied header to recover the free address. -/
def observe (u n : ℕ) (z : State) : View u n :=
  let s := z.mem
  ⟨BucketDraw.read u n (s 104).toNat z,(s 252).toNat,(s 253).toNat,decide (s 254 = 1),
    decide (s 255 = 1),s 251,readIDs s,readRaw n s,
    if s 255 = 0 then some (s 22).toNat else none,
    if s 255 = 0 then (s 249).toNat else
      (s 253).toNat + 2*(if s 254 = 1 then (s 252).toNat else 0)⟩

def reference (D : Data m n) (a : D.Draw) : View D.u n :=
  ⟨a,D.K a,D.base,decide (D.K a ≤ D.Q),decide (D.Q < D.total a),(D.Q : ℤ) - D.total a,
    if D.Pass a then (FlexBucket.stable a D.xs).map positions else [],
    if D.Pass a then hashPairs a D.xs else [],
    if D.Pass a then some (chosen (hashPairs a D.xs)).length else none,D.next a⟩

theorem Outcome.view (h : Outcome D P s a z k) : observe D.u n z = reference D a := by
  have o := h.output
  have tape : BucketDraw.read D.u n D.p z = a :=
    (BucketDraw.read_eq h.frame.tape).trans (BucketDraw.decode_encode a)
  simp only [observe,reference,h.frame.worker.base,Int.toNat_natCast,tape,o.read,o.raw_or_empty,
    o.count,o.base,o.balance,o.decision.1,o.decision.2.1,o.decision.2.2.2]
  by_cases ok : D.Pass a
  · simp only [ok,↓reduceIte,(o.handoff ok).count,(o.built ok).next,Int.toNat_natCast,
      Data.next]
  · simp only [ok,↓reduceIte,Data.next]
    rfl

variable {μ : PMF (Flow.Exit D.Draw)}

namespace Joint

variable (j : Joint D P s μ)
include j

theorem realize (a : D.Draw) :
    ∃ x ∈ μ.support, x.value = a ∧ Outcome D P s a x.state x.ticks := by
  have ha := Truncate.mem_uniform a
  rw [← j.uniform] at ha
  obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
  exact ⟨x,hx,rfl,j.supported x hx⟩

/-- The graph includes the actual draw, both decisions, the untruncated
count, the ordered occurrence IDs, the signed pairs and the group count. -/
theorem graph : μ.map (fun x => observe D.u n x.state) =
    (Truncate.uniform D.Draw).map (reference D) := by
  obtain ⟨_,_,_,_,_,c,_,rfl⟩ := j.coupled
  rw [BucketJoint.exits,PMF.map_comp]
  apply congrArg (PMF.map · (Truncate.uniform D.Draw))
  funext a
  exact (c.result a).view

theorem tape_law :
    μ.map (fun x => (Draw.observe D.p (BucketDraw.len D.u n) x.state,
      observe D.u n x.state)) =
      (Truncate.uniform (Fin (BucketDraw.len D.u n) → Bool)).map fun bits =>
        (bits,reference D (Truncate.readDraw (k := BucketDraw.k D.u) bits)) := by
  obtain ⟨_,_,finish,_,_,c,_,rfl⟩ := j.coupled
  rw [BucketJoint.exits,PMF.map_comp,← Truncate.readDraw_uniform,PMF.map_comp]
  apply congrArg (PMF.map · (Truncate.uniform (Fin (BucketDraw.len D.u n) → Bool)))
  funext bits
  let a : D.Draw := Truncate.readDraw bits
  have same : Draw.observe D.p (BucketDraw.len D.u n) (finish a) = BucketDraw.encode a :=
    Pilot.B.drawRead_tagged (Pilot.B.drawTagged_ofFn.mpr (c.result a).frame.tape)
  exact Prod.ext (same.trans (BucketDraw.encode_decode bits)) (c.result a).view

/-- A continuation law, without claiming execution of the second gate
or any calls by the supplied interpreter. -/
theorem runWith (B : Basis m n) (t t₁ t₂ : Fin m → ℚ) (draw : DenseCoeff.Interpreter n PMF) :
    DenseCoeff.runWith D.c B t t₁ t₂ D.shift D.xs D.ys
      (fun r => Truncate.uniform (Fin r → Bool)) draw =
      μ.bind (fun x => continueWith D B t t₁ t₂ draw x.state.mem) := by
  have eq : DenseCoeff.runWith D.c B t t₁ t₂ D.shift D.xs D.ys
      (fun r => Truncate.uniform (Fin r → Bool)) draw =
      (Truncate.uniform D.Draw).bind
        (DenseCoeff.onDrawWith D.c B t t₁ t₂ D.shift D.xs D.ys draw) := by
    unfold DenseCoeff.runWith
    rw [Nat.log2_eq_log_two,← Truncate.readDraw_uniform,PMF.bind_map]
    rfl
  rw [eq,← j.uniform,PMF.bind_map]
  apply Flow.bind_on
  intro x hx
  exact (j.supported x hx).output.continue_dense B t t₁ t₂ draw

end Joint

#print axioms Outcome.view
#print axioms Joint.realize
#print axioms Joint.graph
#print axioms Joint.tape_law
#print axioms Joint.runWith

end CVPRelease.GroupGate
