import ExactCVP.ReleaseGroupGatePending

/-! # Boundary fixtures with a relocated return and arbitrary dirty memory -/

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

namespace Test

variable {m n : ℕ} {D : Data m n} {P : Program} {s : State}

def host : Program := List.replicate 17 .halt ++ jointProgram 17 ++ [.halt]

theorem embedded : At host 17 (jointProgram 17) := by
  intro i hi
  rw [host,List.getElem?_append_left (by simp; omega),List.getElem?_append_right (by simp)]
  simp

/-- Supply exactly the public scalar arguments. All six source regions,
the control word, the scratch bank and the free suffix are left as given. -/
noncomputable def install (D : Data m n) (s : Memory) : Memory :=
  let u := ((((s.update 100 D.u).update 101 n).update 102 D.Q).update 103 D.rows).update 104 D.p
  let v := (((u.update 120 m).update 121 n).update 122 D.u).update 123 D.v
  let r := (((v.update 124 D.c.h).update 125 D.c.q).update 126 D.matrix).update 127 D.first
  (((r.update 128 D.second).update 129 D.rows).update 130 D.other).update 131 D.offset

noncomputable def start (D : Data m n) (s : State) : State :=
  {s with pc := 17,halted := false,mem := install D s.mem}

theorem installed (D : Data m n) (s : Memory) :
    BucketDraw.Entry (install D s) D.u n D.Q D.rows D.p ∧ Ports D (install D s) := by
  constructor <;> constructor <;> simp [install,Finsupp.update_apply]

theorem install_high (D : Data m n) (s : Memory) (i : ℕ) (hi : 256 < i) :
    install D s i = s i := by
  have ne (x : ℕ) (hx : x ≤ 256) : i ≠ x := by omega
  simp [install,Finsupp.update_apply,ne]

theorem one_run (h : Input D s.mem) (one : D.u = 1) (live : s.halted = false)
    (place : At P s.pc (jointProgram s.pc)) (a : D.Draw) :
    ∃ z k, run P k s = PMF.pure z ∧ Outcome D P s a z k := by
  have e := h.worker
  rw [one] at e
  obtain ⟨_,_,v,det,_⟩ := BucketDraw.zero_bits h.layout.high e live
    (BucketJoint.split (split place).1).1
  obtain ⟨st,mid,finish,duration,extra,c⟩ := chain h live place
  have hit := c.worker.first.physical (Truncate.mem_uniform a)
  have ticks : BucketDraw.ticks D.xs.length n = 37 := by
    change BucketDraw.ticks D.u n = _
    rw [one,BucketDraw.ticks_one]
  rw [ticks,det] at hit
  have eq : st a = v := (PMF.mem_support_pure_iff ..).mp hit
  refine ⟨_,_,?_,c.result a⟩
  rw [elapsed,LinftySVP.Algorithm.run_add,BucketJoint.total,LinftySVP.Algorithm.run_add,
    ticks,det,PMF.pure_bind,← eq,(c.worker.tail a).ret.result,PMF.pure_bind,(c.suffix a).result]

/-- With m = n = 0 all six inputs may start exactly at the free word. -/
def emptyDim (u v : ℕ) : Data 0 0 :=
  ⟨CVP.Parameters.paper,⟨0,0,0⟩,List.replicate u 0,List.replicate v 0,0,
    258,258,258,258,258,258,258⟩

theorem empty_input (s : State) {u : ℕ} (pos : 0 < u) (v : ℕ) :
    Input (emptyDim u v) (start (emptyDim u v) s).mem := by
  obtain ⟨e,p⟩ := installed (emptyDim u v) s.mem
  refine ⟨⟨?_,le_rfl,?_,?_,?_,?_,?_,?_⟩,
    ⟨p,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun _ i => Fin.elim0 i,fun _ i => Fin.elim0 i,fun i => Fin.elim0 i⟩,e⟩
  · simpa [Data.u,emptyDim] using pos
  all_goals exact ⟨show 256 < 258 by decide,le_rfl⟩

/-- Exact count for a constant list with zero offset, proved by
multiplicity and the general upper bound. No evaluation of a large join. -/
theorem all_pairs {u r : ℕ} (x : Coeff n) (A : Matrix (Fin r) (Fin n) (ZMod 2)) :
    (hashPairs (A,0) (List.replicate u x)).length = u*u := by
  have upper := FlexBucket.count_bound (A,0) (List.replicate u x)
  rw [List.length_replicate] at upper
  apply le_antisymm upper
  have lower := List.count_le_length (a := (x,x))
    (l := hashPairs (A,0) (List.replicate u x))
  rw [TileRows.hashPairs_count] at lower
  simpa using lower

#print axioms host
#print axioms embedded
#print axioms installed
#print axioms install_high
#print axioms one_run
#print axioms empty_input
#print axioms all_pairs

end Test

end CVPRelease.GroupGate
