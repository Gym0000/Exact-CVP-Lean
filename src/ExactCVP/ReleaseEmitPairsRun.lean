import ExactCVP.ReleaseEmitPairsBody

/-!
# Chronological outer loop and the composable RAM contract

At every guard, the completed part of each array is a prefix indexed
by occurrences, with no hypothesis on the remaining output memory.
-/

namespace CVPRelease.EmitPairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVP.IntegerAveraging Chronology
open Edge (Log Observed ExactRun loopLog)
open Chunks (Access blockLog indirect)

variable {W : Window} {m v : Mem} {p : Bases} {u n h w b D j : ℕ}
    {X : Fin u → Vec n} {R : Fin u → ℕ} {hs : List (Hit u)}

structure Filling (p : Bases) (X : Fin u → Vec n) (R : Fin u → ℕ)
    (hs : List (Hit u)) (D j : ℕ) (m : Mem) : Prop where
  data : Input p X R hs D m
  constants : Constants m
  count : m 23 = (j : ℤ)
  done : ∀ i : Fin hs.length, i.val < hs.length-j → Written p X R D i.val (hs.get i) m

theorem Filling.control (s : Filling p X R hs D j m) (lay : Layout W p u n hs.length) :
    Filling p X R hs D j (m.update ctl 1) := by
  have ctrl : ctl ∈ loopWrites p n hs.length := Finset.mem_union_left _ (by decide)
  have fr := (SameOutside.refl _ m).update ctrl 1
  refine ⟨s.data.keep lay (fr.mono loop_sub), s.constants.keep lay fr,
    by simp [Finsupp.update_apply, show ctl = 256 from rfl, s.count], ?_⟩
  intro i hi
  have xh := lay.outXHigh
  have rh := lay.outRHigh
  have ne (q : ℕ) (hq : 256 < q) : (m.update ctl 1) q = m q :=
    by simp [Finsupp.update_apply, show q ≠ ctl by change q ≠ 256; omega]
  exact ⟨fun r => (ne _ (by omega)).trans ((s.done i hi).coeff r),
    (ne _ (by omega)).trans (s.done i hi).path⟩

/-- Later rows, including later occurrences of the same triple, have
disjoint physical destinations from the completed prefix. -/
theorem Written.later {i k : Fin h} {t : Hit u} (done : Written p X R D i.val t m)
    (lay : Layout W p u n h) (lt : i.val < k.val) (fr : SameOutside (hitWrites p n k.val) m v) :
    Written p X R D i.val t v := by
  have xh := lay.outXHigh
  have rh := lay.outRHigh
  have before := Nat.mul_le_mul_right n lt
  rw [Nat.succ_mul] at before
  constructor
  · intro r
    have ne : p.outX+i.val*n+r.val ≠ p.outR+k.val := by
      intro eq
      have mem := Edge.row_mem p.outX i r
      rw [eq] at mem
      exact Finset.disjoint_left.mp lay.dest mem (out_route p k)
    exact (fr _ (by simp only [hitWrites, Finset.mem_union, mem_loop, mem_rg, Finset.mem_singleton]
                    omega)).trans (done.coeff r)
  · have free : p.outR+i.val ∉ rg (p.outX+k.val*n) n := fun mem =>
      Finset.disjoint_left.mp lay.dest (out_row p n k mem) (out_route p i)
    rw [mem_rg] at free
    exact (fr _ (by simp only [hitWrites, Finset.mem_union, mem_loop, mem_rg, Finset.mem_singleton]
                    omega)).trans done.path

theorem Filling.step (k : Fin hs.length) (s : Filling p X R hs D (k.val+1) m)
    (lay : Layout W p u n hs.length) (fit : Widths w b X R) (wide : payload w b D ≤ W.width) :
    ∃ v, Trace W body m v (bodyTicks n) (loopWrites p n hs.length) (bodyLog p X R hs D k) ∧
      Filling p X R hs D k.val v := by
  obtain ⟨v, path, count, hit⟩ := body_exact lay s.data fit wide s.constants k s.count
  have all := path.enlarge (hit_sub p n (forward k))
  refine ⟨v, all, s.data.keep lay (all.frame.mono loop_sub), s.constants.keep lay all.frame,
    count, ?_⟩
  intro i hi
  have idx : (forward k).val = hs.length-(k.val+1) := rfl
  by_cases e : i.val = (forward k).val
  · rw [show i = forward k from Fin.ext e]
    exact hit
  · exact (s.done i (by omega)).later lay (k := forward k) (by omega) path.frame

/-- The returned row table has exactly the layout used by PackRows. -/
structure Result (p : Bases) (X : Fin u → Vec n) (R : Fin u → ℕ) (hs : List (Hit u))
    (D w b : ℕ) (v : Mem) : Prop where
  input : Input p X R hs D v
  coeff : Edge.TableAt v p.outX (rows X hs)
  paths : ∀ i : Fin hs.length, v (p.outR+i.val) = (routes R D hs i : ℤ)
  fit : Widths w b (rows X hs) (routes R D hs)
  positive : 0 < D
  done : v 23 = 0
  control : v ctl = 1

/-- Exact execution also supplies the complete indirect access schedule. -/
theorem emitPairs_exact (lay : Layout W p u n hs.length) (data : Input p X R hs D m)
    (pos : 0 < D) (fit : Widths w b X R) (wide : payload w b D ≤ W.width) :
    ∃ v, Trace W emitPairs m v (ticks n hs.length) (writes p n hs.length)
        (schedule p X R hs D) ∧ Result p X R hs D w b v := by
  obtain ⟨s, init, c, count⟩ := init_exact lay data.args
  have sub : rg 20 4 ⊆ writes p n hs.length :=
    (by decide : rg 20 4 ⊆ regs).trans Finset.subset_union_left
  have first := init.enlarge sub
  have start : Filling p X R hs D hs.length s :=
    ⟨data.keep lay first.frame, c, count, fun i hi => by omega⟩
  have ctrl : ctl ∈ loopWrites p n hs.length := Finset.mem_union_left _ (by decide)
  obtain ⟨v, loop, done, last⟩ := Trace.countdown (reg := 23) (b := body)
    (I := Filling p X R hs D) lay.room ctrl lay.count (bodyLog_length p X R hs D)
    (fun _ _ inv => inv.count) (fun _ _ inv => inv.control lay)
    (fun k _ inv => inv.step k lay fit wide) start
  have complete (i : Fin hs.length) := done.done i (by omega)
  exact ⟨v, first.seq (loop.enlarge loop_sub), done.data, fun i => (complete i).coeff,
    fun i => (complete i).path, ⟨fun i => (fit.outputs (t := hs.get i) D).1,
      fun i => (fit.outputs (t := hs.get i) D).2⟩, pos, by simpa using done.count, last⟩

/-- A returning fragment usable directly by the library composition rules. -/
theorem emitPairs_run (lay : Layout W p u n hs.length) (data : Input p X R hs D m)
    (pos : 0 < D) (fit : Widths w b X R) (wide : payload w b D ≤ W.width) :
    Runs W emitPairs m (ticks n hs.length) (writes p n hs.length) (Result p X R hs D w b) := by
  obtain ⟨_, path, result⟩ := emitPairs_exact lay data pos fit wide
  exact path.toExactRun.runs result

theorem emitPairs_bounded (lay : Layout W p u n hs.length) (data : Input p X R hs D m)
    (pos : 0 < D) (fit : Widths w b X R) (wide : payload w b D ≤ W.width) :
    Runs W emitPairs m (27*((n+1)*hs.length+1)) (writes p n hs.length) (Result p X R hs D w b) :=
  (emitPairs_run lay data pos fit wide).mono (Finset.Subset.refl _) (rate ..).2 (fun _ _ r => r)

#print axioms emitPairs_exact
#print axioms emitPairs_run
#print axioms emitPairs_bounded

end CVPRelease.EmitPairs
