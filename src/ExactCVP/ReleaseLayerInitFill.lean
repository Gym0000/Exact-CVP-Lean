import ExactCVP.ReleaseLayerInitCode

/-!
# Writing the identity permutation

The invariant records just the suffix already written. The log also
specifies the transferred word at each store in the placed program.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm renaming Memory → Mem

namespace CVPRelease.LayerInit
open EmitPairs (Trace)
open Chunks (blockLog indirect)
open Pilot.B (sortWord)

def idLog {u : ℕ} (dst : ℕ) (i : Fin u) : Edge.Log :=
  [none,none,some (.write (dst+i.val) (i.val : ℤ))]

def fillLog (dst u : ℕ) := Edge.loopLog (idLog (u := u) dst) u le_rfl

def schedule (a : Source) : Edge.Log := List.replicate 23 none ++ fillLog a.ids a.u

structure Counting (dst u j : ℕ) (s : Mem) : Prop where
  ptr : s 201 = (dst : ℤ)
  one : s 21 = 1
  count : s 22 = (j : ℤ)
  suffix : ∀ i, j ≤ i → i < u → s (dst+i) = (i : ℤ)

variable {W : Window} {m v : Mem} {dst u j : ℕ}

theorem Counting.ctrl (h : Counting dst u j m) (high : 256 < dst) :
    Counting dst u j (m.update ctl 1) := by
  have eq : ctl = 256 := rfl
  refine ⟨by simp [eq,h.ptr],by simp [eq,h.one],by simp [eq,h.count],?_⟩
  intro i hi hu
  simp [eq,show dst+i ≠ 256 by omega,h.suffix i hi hu]

theorem id_step (high : 256 < dst) (last : dst+u ≤ W.hi) (i : Fin u)
    (h : Counting dst u (i.val+1) m) :
    ∃ v, Trace W (block idOps) m v 3 (fillWrites dst u) (idLog dst i) ∧
      Counting dst u i.val v := by
  have addr : ((dst : ℤ)+i.val).toNat = dst+i.val := by omega
  have ne (q : ℕ) (hq : q ≤ 256) : q ≠ dst+i.val := by omega
  have safe : safeBlock W idOps m := by
    simp [idOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,memoryAddresses,operands,
      Finsupp.update_apply,h.count,h.one,h.ptr,addr]
    repeat' apply And.intro
    all_goals first | exact sortWord (by omega) (by omega) | exact address_word (by omega) | omega
  have put : writesIn (insert (dst+i.val) loopRegs) idOps m := by
    simp [idOps,writesIn,Named.Op.lower,writeAddress,eval,Finsupp.update_apply,
      h.count,h.one,h.ptr,addr,mem_loop]
  have log : blockLog idOps m = idLog dst i := by
    simp [idOps,idLog,blockLog,Named.Op.lower,instruction,eval,indirect,
      Finsupp.update_apply,h.count,h.one,h.ptr,addr]
  have step := Trace.ops idOps safe put (by simp [idOps,Named.Op.lower]) log rfl
  have sub : insert (dst+i.val) loopRegs ⊆ fillWrites dst u :=
    Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ (mem_rg.mpr ⟨by omega,by omega⟩),
      Finset.subset_union_left⟩
  refine ⟨_,step.enlarge sub,?_,?_,?_,?_⟩
  · exact (step.frame 201 (by simp only [Finset.mem_insert,mem_loop]; omega)).trans h.ptr
  · exact (step.frame 21 (by simp only [Finset.mem_insert,mem_loop]; omega)).trans h.one
  · simp [idOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,h.count,h.one,h.ptr,addr,ne]
  · intro k hk hu
    rcases hk.eq_or_lt with rfl | lt
    · simp [idOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,h.count,h.one,h.ptr,addr]
    · exact (step.frame _ (by simp only [Finset.mem_insert,mem_loop]; omega)).trans
        (h.suffix k lt hu)

/-- Uniform in the length. For zero rows there is just the failed test
and the two-instruction exit transfer. -/
theorem fill_exact (high : 256 < dst) (last : dst+u ≤ W.hi)
    (ptr : m 201 = (dst : ℤ)) (one : m 21 = 1) (count : m 22 = (u : ℤ)) :
    ∃ v, Trace W fill m v (6*u+3) (fillWrites dst u) (fillLog dst u) ∧
      v 22 = 0 ∧ v ctl = 1 ∧ (∀ i < u, v (dst+i) = (i : ℤ)) ∧
      WordsAt v dst (Radix.encode (List.finRange u)) := by
  have start : Counting dst u u m := ⟨ptr,one,count,fun _ _ _ => by omega⟩
  have ctrl : ctl ∈ fillWrites dst u := Finset.mem_union_left _ (by decide)
  obtain ⟨z,path,done,exit⟩ := Trace.countdown (reg := r[22]) (cost := 3)
    (W := W) (f := idLog dst) (I := Counting dst u) (b := block idOps)
    (show 256 < W.hi by omega) ctrl (by omega : u ≤ W.hi) (fun _ => rfl)
    (fun _ _ h => h.count) (fun _ _ h => h.ctrl high)
    (fun i _ h => id_step high last i h) start
  rw [show u*(3+3)+3 = 6*u+3 by omega] at path
  refine ⟨z,path,done.count,exit,fun i hi => done.suffix i (Nat.zero_le _) hi,Radix.ids_iff.mp ?_⟩
  intro i hi
  simpa using done.suffix i (Nat.zero_le _) (by simpa using hi)

end CVPRelease.LayerInit
