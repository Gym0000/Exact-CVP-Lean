import ExactCVP.ReleaseRootReturnMachine

/-! # The real instruction seen at each indirect access -/
namespace CVPRelease.RootReturn

open LinftySVP.Algorithm (Memory Program State bits addressBits run run_add)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagImage (Local Stage)
open Spec (Basis Coeff)
open ScoreRAM (clearedX clearedV)
open CVPBase.Distance (denominator)

open Chunks (indirect blockLog)
open Spill (Reg Direction)

variable {H w i j : ℕ} {P : Program} {s z u : State}
    {d : Direction} {h : Reg} {rs : List Reg} {tail : Ops} {E : Finset ℕ}

theorem log_length (os : Ops) (m : Memory) : (blockLog os m).length = os.length := by
  induction os generalizing m with
  | nil => rfl
  | cons op os ih => simp only [blockLog,List.length_cons,ih]

theorem observe (q : Paid P H w (Spill.ops d h 0 rs ++ tail) E s z)
    (det : ∀ op ∈ tail, ∀ a, op.lower bank 0 ≠ .fairBit a) :
    Chunks.Follows P s (blockLog (Spill.ops d h 0 rs) s.mem ++
      blockLog tail (evalBlock (Spill.ops d h 0 rs) s.mem)) := by
  rw [← Spill.log_append]
  apply Chunks.follows_block _ _ q.start
  · rw [fixed]
    exact q.site
  · rw [List.forall_mem_append]
    exact ⟨Spill.no_random d h rs 0,det⟩

theorem transfer_at (q : Paid P H w (Spill.ops d h 0 rs ++ tail) E s z)
    (det : ∀ op ∈ tail, ∀ a, op.lower bank 0 ≠ .fairBit a)
    (ok : Spill.Valid h rs) (high : 258 ≤ H) (ptr : s.mem h.val = (H:ℤ))
    (hi : i < rs.length) (hj : j < 3) (seen : u ∈ (run P (3*i+j) s).support) :
    indirect u.mem P[u.pc]? =
      if j = 2 then some (Spill.access d (H+i) (s.mem (Spill.src d rs[i] (H+i)))) else none := by
  have log := Spill.log_at ok high ptr d 0 hi hj
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp log
  rw [observe q det _ (by rw [List.length_append]; omega) _ seen,List.getElem_append_left lt]
  exact eq

theorem publishing : ∀ op ∈ publish, ∀ a, op.lower bank 0 ≠ .fairBit a := by
  simp [publish,LinftySVP.Algorithm.Structured.Named.Op.lower]

theorem copying : ∀ op ∈ copy, ∀ a, op.lower bank 0 ≠ .fairBit a := by
  simp [copy,Transfers.ops,Transfers.op,LinftySVP.Algorithm.Structured.Named.Op.lower]

theorem Paid.store (q : Paid P H w saveOps (saveWrites H) s z)
    (high : 258 ≤ H) (ptr : s.mem 113 = (H:ℤ)) (hi : i < sources.length)
    (seen : u ∈ (run P (3*i+2) s).support) :
    indirect u.mem P[u.pc]? = some (.write (H+i) (s.mem sources[i].val)) :=
  transfer_at (d:=.save) q publishing sources_ok high ptr hi (by decide : 2 < 3) seen

theorem Paid.load (q : Paid P H w loadOps loadWrites s z)
    (high : 258 ≤ H) (ptr : s.mem 148 = (H:ℤ)) (hi : i < ports.length)
    (seen : u ∈ (run P (3*i+2) s).support) :
    indirect u.mem P[u.pc]? = some (.read (H+i) (s.mem (H+i))) :=
  transfer_at (d:=.restore) q copying ports_ok high ptr hi (by decide : 2 < 3) seen

theorem Paid.save_prefix (q : Paid P H w saveOps (saveWrites H) s z)
    (high : 258 ≤ H) (le : j ≤ 46) (seen : u ∈ (run P j s).support) :
    (∀ k, 140 ≤ k → k ≤ 199 → k ≠ 148 → u.mem k = s.mem k) ∧
    (∀ k, 257 ≤ k → k < H ∨ H+14 ≤ k → u.mem k = s.mem k) :=
  ⟨fun _ _ _ _ => q.frame le seen _ (by rw [mem_save]; omega),
   fun _ _ _ => q.frame le seen _ (by rw [mem_save]; omega)⟩

theorem Paid.load_prefix (q : Paid P H w loadOps loadWrites s z)
    (le : j ≤ 46) (seen : u ∈ (run P j s).support) :
    (∀ k, 140 ≤ k → u.mem k = s.mem k) ∧ u.mem 126 = s.mem 126 ∧
    u.mem 117 = s.mem 117 ∧ u.mem 118 = s.mem 118 ∧ u.mem 113 = s.mem 113 :=
  ⟨fun _ _ => q.frame le seen _ (by rw [mem_load]; omega),
    q.frame le seen _ (by rw [mem_load]; decide),q.frame le seen _ (by rw [mem_load]; decide),
    q.frame le seen _ (by rw [mem_load]; decide),q.frame le seen _ (by rw [mem_load]; decide)⟩

#print axioms Paid.store
#print axioms Paid.load
#print axioms Paid.save_prefix
#print axioms Paid.load_prefix

end CVPRelease.RootReturn
