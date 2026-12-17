import ExactCVP.ReleaseVarianceRAMStep

/-!
# Forward scan

In addition to all completed records, the invariant retains a frame relative
to the original memory. In particular the unprocessed part of the destination
still contains the caller's words when the next iteration starts.
-/

namespace CVPRelease.VarianceRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits tapeBound)
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)


variable {k H p j : ℕ} {W : Window} {m u m₀ : Memory} {a : Bases} {x : Data k}

structure Invariant {k : ℕ} (x : Data k) (a : Bases) (H p : ℕ) (m₀ : Memory)
    (left : ℕ) (m : Memory) : Prop where
  input : Input x a p m
  prog : Progress x H (k-left) left m
  pairs : ∀ i : Fin k, i.val < k-left → WordsAt m (a.qs+2*i.val) (qw (x.q i))
  frame : SameOutside (scanWrites a.qs (k-left)) m₀ m

theorem Invariant.transfer (l : Separate a k) (v : Invariant x a H p m₀ j m) :
    Invariant x a H p m₀ j (m.update ctl 1) := by
  have f := SameOutside.update_singleton m ctl 1
  have sub : ({ctl} : Finset ℕ) ⊆ temps := Finset.singleton_subset_iff.mpr ctl_mem_temps
  have keep (r : ℕ) (nr : r ≠ 256) := f r (by rw [Finset.mem_singleton]; exact nr)
  refine ⟨v.input.frame l (f.mono (sub.trans (temp_sub ..))),
    ⟨(keep 211 (by decide)).trans v.prog.index, (keep 210 (by decide)).trans v.prog.counter,
     (keep 212 (by decide)).trans v.prog.peak, v.prog.small⟩, ?_,
    v.frame.trans (f.mono (sub.trans (temp_scan ..)))⟩
  intro i hi r
  have := l.qsHigh
  exact (keep _ (by omega)).trans (v.pairs i hi r)

theorem init_run (l : Layout W a k H p) (h : Input x a p m) :
    Runs W (block initOps) m 3 (scanWrites a.qs k) (Invariant x a H p m k) := by
  have wr : writesIn bankWrites initOps m := by
    simp [initOps, writesIn, Named.Op.lower, writeAddress, mem_bank]
  have f := evalBlock_frame wr
  have start : Runs W (block initOps) m 3 bankWrites (Invariant x a H p m k) := by
    refine Runs.block initOps ?_ wr ⟨h.frame l.toSeparate
      (f.mono (Finset.subset_union_left.trans (scan_sub ..))),
      ⟨?_, ?_, ?_, ?_⟩, fun _ hi => False.elim (by omega),
      f.mono Finset.subset_union_left⟩
    · have room := l.room
      have bound := CenterRAM.addrWord l.cut
      simp [initOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
        memoryAddresses, Finsupp.update_apply, h.cut]
      omega
    all_goals simp [initOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, h.cut,
      Data.peak_zero]
  exact start.mono Finset.subset_union_left le_rfl (fun _ _ v => v)

theorem round_run (l : Layout W a k H p) (fit : x.fieldBits ≤ H)
    (hj : j < k) (v : Invariant x a H p m₀ (j+1) m) :
    Runs W body m (bodyTicks H) (scanWrites a.qs k) (Invariant x a H p m₀ j) := by
  let i : Fin k := ⟨k-(j+1), by omega⟩
  have idx : i.val = k-(j+1) := rfl
  have next : k-j = i.val+1 := by omega
  apply (one_step l v.input fit i (by omega) v.prog).mono (one_sub a.qs i) le_rfl
  rintro u f ⟨prog, pair⟩
  refine ⟨v.input.frame l.toSeparate (f.mono ((one_sub a.qs i).trans (scan_sub ..))),
    by rwa [next], ?_, ?_⟩
  · intro b hb
    rcases lt_or_eq_of_le (show b.val ≤ i.val by omega) with earlier | eq
    · intro r
      have hr : r.val < 2 := r.isLt
      have := l.qsHigh
      refine (f _ ?_).trans (v.pairs b earlier r)
      rw [oneWrites, Finset.mem_union, mem_bank, mem_rg]
      omega
    · rwa [Fin.ext eq]
  · have old : scanWrites a.qs (k-(j+1)) ⊆ scanWrites a.qs (k-j) :=
      Finset.union_subset_union (Finset.Subset.refl _) (rg_mono (by omega))
    have new : oneWrites (a.qs+2*i.val) ⊆ scanWrites a.qs (k-j) :=
      Finset.union_subset_union (Finset.Subset.refl _) (rg_subset (by omega) (by omega))
    exact (v.frame.mono old).trans (f.mono new)

theorem loop_run (l : Layout W a k H p) (fit : x.fieldBits ≤ H)
    (v : Invariant x a H p m₀ k m) :
    Runs W loop m (k*(bodyTicks H+3)+3) (scanWrites a.qs k) (Invariant x a H p m₀ 0) :=
  Runs.countdown (r := r[210]) (body := body) (I := Invariant x a H p m₀)
    l.room (temp_scan _ _ ctl_mem_temps) l.cut v (fun _ _ h => h.prog.counter)
    (fun _ _ h => h.transfer l.toSeparate) (fun _ _ hj h => round_run l fit hj h)

/-- The result also records the exhausted counter and the final forward cursor. -/
structure Scanned {k : ℕ} (x : Data k) (a : Bases) (H : ℕ) (m : Memory) : Prop where
  pairs : ∀ i : Fin k, WordsAt m (a.qs+2*i.val) (qw (x.q i))
  prog : Progress x H k 0 m

theorem scan_run (l : Layout W a k H p) (h : Input x a p m) (fit : x.fieldBits ≤ H) :
    Runs W scan m (scanTicks k H) (scanWrites a.qs k) (Scanned x a H) := by
  apply (init_run l h).seq_same
  intro u _ v
  exact (loop_run l fit v).result fun _ _ out =>
    ⟨fun i => out.pairs i i.isLt, out.prog⟩

#print axioms scan
#print axioms round_run
#print axioms loop_run
#print axioms scan_run

end CVPRelease.VarianceRAM
