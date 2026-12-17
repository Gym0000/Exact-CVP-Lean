import ExactCVP.ReleaseIssuedBlocks

/-! # The physical transition from a resident wire to a decoder start -/

namespace CVPRelease.Issued

open LinftySVP.Algorithm (Memory Program State bits WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Guest (Clean)

variable {p q l n : ℕ} {a : ℤ} {s t : Memory} {H : Program} {x : List Bool} {u : State}

/-- The pointer registers and header are the only address inputs. -/
structure Ports (p q n l : ℕ) (a : ℤ) (s : Memory) : Prop where
  high : 258 ≤ p
  below : q ≤ p
  fits : n ≤ l
  base : s 204 = (p : ℤ)
  header : s p = (l : ℤ)
  cols : s 231 = (n : ℤ)
  factor : s 222 = a
  matrix : s 226 = (q : ℤ)

def setupWindow (p l : ℕ) (a : ℤ) := DenomRAM.window (frontier p l) (bits a)

theorem prologue_exact (h : Ports p q n l a s) :
    ∃ t, Edge.ExactRun (setupWindow p l a) prologue s t 12 changes ∧
      Descriptors p q n l a t := by
  obtain ⟨v,first,regs⟩ := save_exact (W := setupWindow p l a) h.high h.below h.fits
    le_rfl le_rfl h.base h.header h.cols h.factor h.matrix
  obtain ⟨z,last,desc⟩ := address_exact (W := setupWindow p l a) h.high le_rfl regs
  exact ⟨z, (first.enlarge Finset.subset_union_left).seq
    (last.enlarge Finset.subset_union_right), desc⟩

theorem prologue_runs (h : Ports p q n l a s) :
    Runs (setupWindow p l a) prologue s 12 changes (Descriptors p q n l a) := by
  obtain ⟨_,path,res⟩ := prologue_exact h
  exact path.runs res

/-- The exact twelve charges, frame and all intermediate write targets
refer to the supplied host at its current PC. -/
theorem prologue_placed (h : Ports p q n l a u.mem) (live : u.halted = false)
    (pl : At H u.pc (setup u.pc)) :
    ∃ v, QueryRAM.Returned (setupWindow p l a) H u v prologue 12 12 changes ∧
      Descriptors p q n l a v.mem := by
  obtain ⟨t,path,res⟩ := prologue_exact h
  obtain ⟨v,mem,pc,alive,span⟩ := path.steps u rfl
  subst t
  have spans := span H live pl
  have full := spans v.pc pc.ge
  exact ⟨v, ⟨pc, alive live, le_rfl, full.run,
    QueryRAM.billed path deterministic live pl full.run (alive live),
    spans, path.writes, path.writes H u rfl live pl, path.frame,
    by rw [QueryRAM.charge_eq]; exact full.time⟩, res⟩

theorem setup_frame (fr : SameOutside changes s t) (i : ℕ) (hi : 228 < i) : t i = s i :=
  fr i (by rw [mem_changes]; omega)

theorem source_of_same (src : Install.Source p x s)
    (fr : ∀ i ≤ x.length, t (p+i) = s (p+i)) : Install.Source p x t := by
  refine ⟨(fr 0 (Nat.zero_le _)).trans src.header, fun i => ?_⟩
  rw [Nat.add_assoc, fr (1+i.val) (by omega)]
  rw [← Nat.add_assoc]
  exact src.tags i

/-- The arbitrary-placement prologue establishes every service precondition.
The temporary workspace at and above the frontier is the only clean region
needed by this lemma. -/
theorem start (h : Ports p q n x.length a u.mem) (pos : 0 < n)
    (src : Install.Source p x u.mem) (bank : Clean (frontier p x.length) u.mem)
    (live : u.halted = false) (well : WellFormed u) (pl : At H u.pc (setup u.pc)) :
    ∃ v, QueryRAM.Returned (setupWindow p x.length a) H u v prologue 12 12 changes ∧
      Descriptors p q n x.length a v.mem ∧
      Decode.Start (frontier p x.length) p (out p x.length) (dst p x.length) n v x := by
  obtain ⟨v,ret,desc⟩ := prologue_placed h live pl
  have hi := h.high
  have src' : Install.Source p x v.mem :=
    source_of_same src (fun _ _ => setup_frame ret.frame _ (by omega))
  have fits : p+1+x.length ≤ frontier p x.length := by unfold frontier dst out; omega
  have clean : Clean (frontier p x.length) v.mem :=
    fun i ihi => (setup_frame ret.frame i (by omega)).trans (bank i ihi)
  have base : BoolCall.Start (frontier p x.length) p v x :=
    ⟨ret.live, ret.well well, desc.bank, desc.wire, by omega, by omega, fits,
      src'.header, src'.tags, clean⟩
  exact ⟨v, ret, desc, ⟨⟨base, desc.copy, le_rfl, Nat.le_add_right (dst p x.length) _⟩,
    hi, pos, h.fits, desc.rank, desc.table, le_rfl, le_rfl⟩⟩

#print axioms prologue_runs
#print axioms prologue_placed
#print axioms start

end CVPRelease.Issued
