import ExactCVP.ReleaseEmitPairsStores

/-! # Empty input, zero stride, repeated occurrences and final route digits -/

namespace CVPRelease.EmitPairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVP.IntegerAveraging Chronology
open Edge (Log Observed ExactRun loopLog)
open Chunks (Access blockLog indirect)

variable {W : Window} {p : Bases} {m v : Mem} {u n D w b : ℕ}
    {X : Fin u → Vec n} {R : Fin u → ℕ} {hs : List (Hit u)}

def startup := rg 20 4 ∪ ({256} : Finset ℕ)

/-- The zero-hit path needs just one descriptor, the count. Even the
bases, widths, divisor and dimension can be absent. -/
theorem empty_exact (room : 256 < W.hi) (zero : m 212 = 0) :
    ∃ v, Trace W emitPairs m v 7 startup (List.replicate 7 none) ∧ v 23 = 0 ∧ v ctl = 1 := by
  obtain ⟨s, init, _, count⟩ := init_from_count (h := 0) room (Nat.zero_le _) zero
  let I (j : ℕ) (a : Mem) := a 23 = (j : ℤ)
  have stable (j : ℕ) (a : Mem) (h : I j a) : I j (a.update ctl 1) := by
    simpa [I, Finsupp.update_apply, show ctl = 256 from rfl] using h
  obtain ⟨v, loop, done, last⟩ := Trace.countdown (reg := 23) (b := body)
    (n := 0) (cost := 0) (f := fun _ => []) (I := I) (E := startup)
    room (by decide) (Nat.zero_le W.hi) (fun _ => rfl) (fun _ _ h => h)
    stable (fun i => Fin.elim0 i) count
  exact ⟨v, (init.enlarge Finset.subset_union_left).seq loop, done, last⟩

theorem empty_run (room : 256 < W.hi) (zero : m 212 = 0) :
    Runs W emitPairs m 7 startup (fun v =>
      v 23 = 0 ∧ v ctl = 1 ∧ ∀ q, 256 < q → v q = m q) := by
  obtain ⟨v, path, done, last⟩ := empty_exact room zero
  exact path.toExactRun.runs ⟨done, last,
    fun q hq => path.frame q (by simp only [startup, Finset.mem_union, mem_rg, Finset.mem_singleton]
                                 omega)⟩

theorem empty_placed {P : LinftySVP.Algorithm.Program} {s : LinftySVP.Algorithm.State}
    {L : ℕ} (room : 256 < W.hi) (zero : s.mem 212 = 0)
    (live : s.halted = false) (code : LinftySVP.Algorithm.Structured.At P s.pc (program s.pc))
    (limit : s.pc+45 ≤ L) :
    ∃ z, Groups.Returned W L P s emitPairs 7 startup (fun v => v 23 = 0 ∧ v ctl = 1) z 7 ∧
      AtSteps P 7 s (fun a op => ∀ q ∈ memoryAddresses a op, q ≤ 256) := by
  obtain ⟨v, path, done, last⟩ := empty_exact room zero
  obtain ⟨z, mem, pc, running, charged⟩ := path.steps s rfl
  subst v
  have span := charged P live code L limit
  have pre := path.writes P s rfl live code
  refine ⟨z, ⟨pc, running live, span, le_rfl, span.time, ⟨done, last⟩, path.frame,
    path.writes, pre⟩, ?_⟩
  intro j hj y hy alive op fetch q access
  rcases Burst.address_read_or_written _ _ _ access with read | write
  · by_contra! high
    obtain ⟨_, instr, fetched, account⟩ := path.reads P s rfl live code j hj y hy
    obtain rfl := Option.some.inj (fetched.symm.trans fetch)
    have lt : j < (List.replicate 7 (none : Option Access)).length := by simpa
    have seen := path.observed P s rfl live code j lt y hy
    rw [fetched, account q read high, List.getElem_replicate] at seen
    contradiction
  · have inSet := pre j hj y hy alive op fetch _ write
    simp only [startup, Finset.mem_union, mem_rg, Finset.mem_singleton] at inSet
    omega

/-- A route is still written for every occurrence when the row is empty. -/
theorem zero_columns {X : Fin u → Vec 0} (lay : Layout W p u 0 hs.length)
    (data : Input p X R hs D m) (pos : 0 < D) (fit : Widths w b X R)
    (wide : payload w b D ≤ W.width) :
    Runs W emitPairs m (7 + hs.length*27) (regs ∪ rg p.outR hs.length)
      (fun v => Result p X R hs D w b v ∧
        WordsAt v p.outR (hs.map fun t => (route R D t : ℤ))) := by
  have path := (emitPairs_run lay data pos fit wide).result
    (next := fun v => Result p X R hs D w b v ∧
      WordsAt v p.outR (hs.map fun t => (route R D t : ℤ))) (fun _ _ r => ⟨r, r.words.2⟩)
  simpa [writes, outputs, (rate 0 hs.length).1] using path

/-- Repeating a single hit any number of times writes disjoint copies,
with no relation between the repetition count and the input size. -/
theorem repeated_run (k : ℕ) (t : Hit u) (lay : Layout W p u n k)
    (data : Input p X R (List.replicate k t) D m) (pos : 0 < D)
    (fit : Widths w b X R) (wide : payload w b D ≤ W.width) :
    Runs W emitPairs m (ticks n k) (writes p n k) (fun v =>
      WordsAt v p.outX (cw (List.replicate k (pair X t))) ∧
      WordsAt v p.outR (List.replicate k (route R D t : ℤ))) := by
  have layout : Layout W p u n (List.replicate k t).length := by simpa
  have run := emitPairs_run layout data pos fit wide
  rw [List.length_replicate] at run
  apply run.result
  intro v _ result
  simpa only [List.map_replicate] using result.words

theorem last_digit_run (lay : Layout W p u n hs.length) (data : Input p X R hs D m)
    (pos : 0 < D) (fit : Widths w b X R) (wide : payload w b D ≤ W.width)
    (last : ∀ i, R i < D) :
    Runs W emitPairs m (ticks n hs.length) (writes p n hs.length)
      (fun v => Result p X R hs D w b v ∧ ∀ i : Fin hs.length, v (p.outR+i.val) = 0) :=
  (emitPairs_run lay data pos fit wide).result (fun _ _ res => ⟨res, res.empty_routes last⟩)

#print axioms empty_exact
#print axioms empty_placed
#print axioms zero_columns
#print axioms repeated_run
#print axioms last_digit_run

end CVPRelease.EmitPairs
