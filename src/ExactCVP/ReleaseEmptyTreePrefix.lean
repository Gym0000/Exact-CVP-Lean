import ExactCVP.ReleaseEmptyTreeLaw

/-! # The deterministic suffix and the frame at intermediate ticks -/

namespace CVPRelease.EmptyTree
open LinftySVP.Algorithm (Memory Program State run run_add bits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP CVP.BinaryFiber CVP.IntegerAveraging
open FlagImage (Stage Local)
open CVPRelease.Flow (Exit Segment)
open Guest (Clean)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

def suffix : Text := .seq AppendRoots.combined (move restart)
theorem suffix_clean : coinFree (lowered suffix) = true :=
  coinFree_seq (b := move restart) AppendRoots.combined_clean rfl

namespace Args
variable (a : Args)
noncomputable def suffixWrites (x : a.Label) :=
  PeelRAM.writes (a.source x) a.B ∪ a.copyWrites x ∪ Transfers.touched restart

noncomputable def suffixWindow (x : a.Label) : Window :=
  let p := PeelRAM.window (a.source x) a.B
  let c := AppendRoots.window (a.source x) a.B a.old (a.left-1)
  ⟨258,258+a.next x,p.width+c.width+a.restartWidth,by decide⟩
end Args

variable {a : Args} {xs : List (Vec a.n)} {P : Program} {s y : State}
  {v : a.Matrix → State} {out final copied ret : a.Label → State}
  {delay : a.Label → ℕ} {x : a.Label} {i : ℕ}

theorem writes_eq (a : Args) (x : a.Label) : a.writes x = a.fixedWrites ∪ a.suffixWrites x := by
  change ((prepWrites a ∪ (RouteBatch.writes (a.batch x.1) ∪ PeelRAM.writes (a.source x) a.B)) ∪
      a.copyWrites x) ∪ Transfers.touched restart =
    (prepWrites a ∪ RouteBatch.writes (a.batch x.1)) ∪
      ((PeelRAM.writes (a.source x) a.B ∪ a.copyWrites x) ∪ Transfers.touched restart)
  simp only [Finset.union_assoc]

namespace Physical
variable (r : Physical P s a xs v out final copied ret delay)
include r

theorem suffix_exact (x : a.Label) :
    Edge.ExactRun (a.suffixWindow x) suffix (out x).mem (ret x).mem
      (duration a delay x) (a.suffixWrites x) := by
  have peel := (r.peel x).exactPath
  have store := (r.copy x).trace.toExactRun
  have last := (r.reset x).checked.exactRun (r.reset x).len
  change Edge.ExactRun (AppendRoots.window (a.source x) a.B xs.length (a.left-1))
    AppendRoots.program (final x).mem (copied x).mem (a.copyTicks x)
      (AppendRoots.writes (AppendRoots.cursor a.base xs) (a.words x)) at store
  rw [r.room.length,r.room.ptr] at store
  have bound : (a.suffixWindow x).hi = 258+a.next x := rfl
  have width : (a.suffixWindow x).width = (PeelRAM.window (a.source x) a.B).width +
    (AppendRoots.window (a.source x) a.B a.old (a.left-1)).width + a.restartWidth := rfl
  have p := PeelRAM.widen (W := a.suffixWindow x) peel
    (by rw [bound]; exact Nat.le_add_left ..) (by rw [width]; omega)
  have c := PeelRAM.widen (W := a.suffixWindow x) store
    (by rw [bound]; exact Nat.le_add_left ..) (by rw [width]; omega)
  have e := PeelRAM.widen (W := a.suffixWindow x) last
    (by rw [bound]; exact Nat.le_add_right ..) (by rw [width]; exact Nat.le_add_left ..)
  exact LayerJoin.append (LayerJoin.append p c) e

theorem suffix_runs (x : a.Label) :
    Runs (a.suffixWindow x) suffix (out x).mem (duration a delay x) (a.suffixWrites x)
      (fun m => m = (ret x).mem ∧ Input (a.advance x) m ∧ Data a x m ∧
        AppendRoots.Controller a.base (a.left-1) (xs++a.roots x) m) ∧
    PrefixIn suffix (out x).mem (duration a delay x) (a.suffixWrites x) ∧
    SameOutside (a.suffixWrites x) (out x).mem (ret x).mem := by
  have h := r.suffix_exact x
  have z := r.returned x
  exact ⟨h.runs ⟨rfl,z.input,z.data,z.controller⟩,h.writes,h.frame⟩

theorem suffix_written (x : a.Label) :
    WritePrefix P (out x) (duration a delay x) (a.suffixWrites x) := by
  have p := (r.peel x).returned
  have c := (r.copy x).returned.writes
  change WritePrefix P (final x) (a.copyTicks x)
    (AppendRoots.writes (AppendRoots.cursor a.base xs) (a.words x)) at c
  rw [r.room.ptr] at c
  have pc : WritePrefix P (out x) (copyDelay a delay x)
      (PeelRAM.writes (a.source x) a.B ∪ a.copyWrites x) :=
    writePrefix_append p.span.run (writePrefix_mono p.writes Finset.subset_union_left)
      (writePrefix_mono c Finset.subset_union_right)
  exact writePrefix_append (r.tail x) (writePrefix_mono pc Finset.subset_union_left)
    (writePrefix_mono (r.reset x).prefix_writes Finset.subset_union_right)

/-- Up to the last common clock all branches obey the same frame.
Later prefixes are taken from the actual handoff of this branch. -/
theorem during (x : a.Label)
    (path : (i ≤ a.fixed ∧ y ∈ (run P i s).support) ∨
      ∃ j ≤ duration a delay x, i = a.fixed+j ∧ y ∈ (run P j (out x)).support) :
    y ∈ (run P i s).support ∧ SameOutside (a.writes x) s.mem y.mem ∧
      (∀ q, Bank q → y.mem q = s.mem q) ∧
      (∀ q, 256 < q → (q < a.p ∨ a.next x ≤ q) →
        (q < a.dst ∨ a.dst+a.words x ≤ q) → y.mem q = s.mem q) ∧
      WordsAt y.mem a.base (cw xs) := by
  have both : y ∈ (run P i s).support ∧ SameOutside (a.writes x) s.mem y.mem := by
    rw [writes_eq]
    rcases path with ⟨before,mem⟩ | ⟨j,hj,rfl,mem⟩
    · exact ⟨mem,(r.written.frame _ before _ mem).mono Finset.subset_union_left⟩
    · rw [run_add]
      exact ⟨(PMF.mem_support_bind_iff ..).mpr ⟨_,r.reached x,mem⟩,
        (r.written.frame _ le_rfl _ (r.reached x)).union_trans
          ((r.suffix_written x).frame _ hj _ mem)⟩
  have keep (q : ℕ) (hi : 256 < q) (early : q < a.p ∨ a.next x ≤ q)
      (sep : q < a.dst ∨ a.dst+a.words x ≤ q) := both.2 q (writes_high hi early sep)
  refine ⟨both.1,both.2,fun q h =>
    both.2 q (writes_bank r.start.input.high r.room.high h),keep,?_⟩
  intro k
  have lt : k.val < a.old*a.n := by rw [← r.room.length,← AppendRoots.cw_size]; exact k.isLt
  have earlier : a.base+k.val < a.dst := Nat.add_lt_add_left lt _
  have := r.room.high
  have := r.room.fits x
  exact (keep _ (by omega) (.inl (by omega)) (.inl earlier)).trans (r.room.prior k)

end Physical

theorem program_prefix {m : Memory} (h : Input a m) :
    PrefixIn program m a.fixed a.fixedWrites := by
  intro H y mem live site
  exact tree_prefix (m := y.mem) (a := a) (mem.symm ▸ h) H y rfl live site.first.first

#print axioms suffix
#print axioms suffix_clean
#print axioms Physical.suffix_runs
#print axioms Physical.during
#print axioms program_prefix
end CVPRelease.EmptyTree
