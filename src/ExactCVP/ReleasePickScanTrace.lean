import ExactCVP.ReleasePickScanPair

/-!
# Relocating the two images

The checked image guarantees deterministic instructions and an immediate
arithmetic use after each indirect load. Apply the data bound at offset
zero, then transport it to the actual caller, leaving the host PC in the
time charge.
-/

namespace CVPRelease.PickScan

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)

open LinftySVP.Algorithm (init deterministicState run_add run_halted)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open GaussRAM (relocate Aligned PriceTrace)
open CenterRAM (image image_at)
open VarianceRAM (checked checked_fetch valid valid_step transferReg LocalPrefix)

theorem scan_checked : checked (image scan) = true := rfl
theorem pair_checked : checked (image pair) = true := rfl

variable {P Q : Program} {s v z : State} {base fuel lim D : ℕ}
  {t : Text} {W : Window} {u : Memory}

/-- Compare a prefix at the caller with its corresponding execution at zero.
The live return excludes out-of-range fetches even for the last instruction. -/
theorem relocate_prefix (ok : checked Q = true) (code : At P base (Q.map (relocate base)))
    (same : Aligned base s v) (path : run Q fuel s = PMF.pure z) (done : z.halted = false)
    (bounds : LinftySVP.Algorithm.LinkedBounds.PrefixBounds Q s fuel lim D) :
    LocalPrefix P base (base+Q.length) v fuel lim D := by
  intro j
  induction j generalizing s v fuel with
  | zero =>
    intro hj y hy
    obtain rfl : y = v := (PMF.mem_support_pure_iff _ _).mp hy
    obtain ⟨op, fetch⟩ : ∃ op, Q[s.pc]? = some op := by
      cases read : Q[s.pc]? with
      | some op => exact ⟨op, rfl⟩
      | none =>
        cases fuel with
        | zero => omega
        | succ fuel =>
          have stop : step Q s = PMF.pure {s with halted := true} := by
            simp [step, FasterSVP.RAM.step, same.left, read]
          change (step Q s).bind (run Q fuel) = _ at path
          rw [stop, PMF.pure_bind, run_halted _ _ _ rfl] at path
          rw [← ExpLoop.same_state path] at done
          contradiction
    obtain ⟨good, next⟩ := checked_fetch ok fetch
    obtain ⟨read, inside⟩ := CenterRAM.relocated code fetch
    have pc := same.pc
    refine ⟨same.right, by omega, by omega, relocate base op, pc.symm ▸ read,
      by cases op <;> exact good, ?_, ?_⟩
    · rw [same.mem]
      exact GaussRAM.bounds_relocate base
        (bounds 0 hj s ((PMF.mem_support_pure_iff _ _).mpr rfl) same.left op fetch)
    · intro r reg
      have eq : transferReg (relocate base op) = transferReg op := by cases op <;> rfl
      obtain ⟨b, get, use⟩ := next r (eq ▸ reg)
      obtain ⟨hit, size⟩ := CenterRAM.relocated code get
      rw [← Nat.add_assoc, ← pc] at hit
      exact ⟨by omega, _, hit, CenterRAM.uses_shift base use⟩
  | succ j ih =>
    intro hj y hy
    cases fuel with
    | zero => omega
    | succ fuel =>
      change (step Q s).bind (run Q fuel) = _ at path
      cases read : Q[s.pc]? with
      | none =>
        have stop : step Q s = PMF.pure {s with halted := true} := by
          simp [step, FasterSVP.RAM.step, same.left, read]
        rw [stop, PMF.pure_bind, run_halted _ _ _ rfl] at path
        rw [← ExpLoop.same_state path] at done
        contradiction
      | some op =>
        have okOp := (checked_fetch ok read).1
        have hit : P[v.pc]? = some (relocate base op) := by
          rw [same.pc]
          exact (CenterRAM.relocated code read).1
        have allowed : valid (relocate base op) = true := by cases op <;> exact okOp
        change y ∈ ((step P v).bind (run P j)).support at hy
        rw [valid_step okOp same.left read, PMF.pure_bind] at path
        rw [valid_step allowed same.right hit, PMF.pure_bind] at hy
        refine ih (same.advance op) path ?_ (Nat.lt_of_succ_lt_succ hj) y hy
        intro k hk q hq
        apply bounds (k+1) (Nat.succ_lt_succ hk) q
        change q ∈ ((step Q s).bind (run Q k)).support
        rwa [valid_step okOp same.left read, PMF.pure_bind]

theorem local_prefix (ok : checked (image t) = true) (path : Steps W t s.mem u fuel)
    (live : s.halted = false) (code : At P s.pc (fragment ctl (lowered t) s.pc)) :
    LocalPrefix P s.pc (s.pc+(lowered t).size) s fuel W.hi (W.env (lowered t).size).width := by
  obtain ⟨y, _, _, running, go⟩ := path (init s.mem) rfl
  have ref := go (image t) rfl (At.self _) (lowered t).size (by change 0 + _ ≤ _; rw [Nat.zero_add])
  rw [image_at] at code
  have h := relocate_prefix ok code (s := init s.mem) (v := s)
    ⟨rfl, rfl, rfl, live⟩ ref.run (running rfl) ref.prefix
  rwa [show (image t).length = (lowered t).size from fragment_length ..] at h

#print axioms scan_checked
#print axioms pair_checked
#print axioms local_prefix

end CVPRelease.PickScan
