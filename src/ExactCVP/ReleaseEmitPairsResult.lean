import ExactCVP.ReleaseEmitPairsAccess

/-!
# Reading back the physical arrays and joining producer results

All statements below concern the actual memory. In particular the flat
interface uses the library encoding of signed coefficient rows. The two
producer specializations require only the already returned triples and
the ordinary emitter descriptors and resident inputs.
-/

namespace CVPRelease.EmitPairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVP.IntegerAveraging Chronology
open Edge (Log Observed ExactRun loopLog)
open Chunks (Access blockLog indirect)

variable {W : Window} {m v : Mem} {p : Bases} {u n w b D : ℕ}
    {X : Fin u → Vec n} {R : Fin u → ℕ} {hs : List (Hit u)}

theorem Result.read (res : Result p X R hs D w b v) (i : Fin hs.length) :
    let t := hs.get i
    (∀ j : Fin n, v (p.outX+i.val*n+j.val) = (X t.2.1 j + X t.2.2 j) / 2) ∧
    v (p.outR+i.val) = ((R t.1 / D : ℕ) : ℤ) :=
  ⟨res.coeff i, res.paths i⟩

/-- A statement in terms of the original memory, including the signed
division as performed by the machine on both kinds of input. -/
theorem Result.raw (res : Result p X R hs D w b v) (data : Input p X R hs D m)
    (i : Fin hs.length) :
    let t := hs.get i
    Middle.Triple m (p.hits+3*i.val) t ∧
    (∀ j : Fin n, v (p.outX+i.val*n+j.val) =
      (m (p.x+t.2.1.val*n+j.val) + m (p.x+t.2.2.val*n+j.val)) / 2) ∧
    v (p.outR+i.val) = m (p.r+t.1.val) / m 216 := by
  intro t
  refine ⟨data.read i, ?_, ?_⟩
  · intro j
    rw [data.table t.2.1 j, data.table t.2.2 j]
    exact (res.read i).1 j
  · rw [data.paths t.1, data.args.divisor, ← Int.natCast_ediv]
    exact res.paths i

theorem table_words (Y : Fin u → Vec n) :
    zm (Matrix.of Y) = cw (List.ofFn Y) := by
  rw [cw, List.flatMap_def, List.map_ofFn]
  rfl

theorem Result.words (res : Result p X R hs D w b v) :
    WordsAt v p.outX (cw (hs.map (pair X))) ∧
    WordsAt v p.outR (hs.map fun t => (route R D t : ℤ)) := by
  constructor
  · rw [← rows_order, ← table_words]
    exact Edge.tableAt_iff_words.mp res.coeff
  · have h : Edge.RowAt v p.outR (fun i => (routes R D hs i : ℤ)) := res.paths
    have eq : hs.map (fun t => (route R D t : ℤ)) =
        List.ofFn (fun i => (routes R D hs i : ℤ)) := by
      change _ = List.ofFn ((Nat.cast : ℕ → ℤ) ∘ routes R D hs)
      rw [← List.map_ofFn, routes_order, List.map_map]
      rfl
    rw [eq]
    exact Edge.rowAt_iff_words.mp h

/-- Both the stored quotient and the discarded digit use the trigger word. -/
theorem Result.route_digit (res : Result p X R hs D w b v) (i : Fin hs.length) :
    let r := R (hs.get i).1
    r % D < D ∧ (r : ℤ) = D * v (p.outR+i.val) + (r % D : ℕ) := by
  intro r
  refine ⟨Nat.mod_lt r res.positive, ?_⟩
  rw [(res.read i).2]
  exact_mod_cast (Nat.div_add_mod r D).symm

/-- At a root with no further digits the quotient array consists of zeros. -/
theorem Result.empty_routes (res : Result p X R hs D w b v) (last : ∀ i, R i < D) :
    ∀ i : Fin hs.length, v (p.outR+i.val) = 0 := by
  intro i
  rw [(res.read i).2, Nat.div_eq_of_lt (last _), Int.natCast_zero]

theorem Result.widths (res : Result p X R hs D w b v) (i : Fin hs.length) :
    (∀ j : Fin n, LinftySVP.Algorithm.bits (v (p.outX+i.val*n+j.val)) ≤ w) ∧
    0 ≤ v (p.outR+i.val) ∧ LinftySVP.Algorithm.bits (v (p.outR+i.val)) ≤ b := by
  rw [res.paths i]
  refine ⟨?_, Int.natCast_nonneg _, res.fit.path i⟩
  intro j
  rw [res.coeff i j]
  exact res.fit.coeff i j

/-- List-only entry and exit, with no assumption about unused cells. -/
theorem words_run (lay : Layout W p u n hs.length) (args : Args p u n hs.length D m)
    (xs : WordsAt m p.x (zm (Matrix.of X)))
    (rs : WordsAt m p.r (List.ofFn fun i => (R i : ℤ)))
    (hits : WordsAt m p.hits (Middle.words hs)) (pos : 0 < D) (fit : Widths w b X R)
    (wide : payload w b D ≤ W.width) :
    Runs W emitPairs m (ticks n hs.length) (writes p n hs.length) (fun v =>
      Result p X R hs D w b v ∧ WordsAt v p.outX (cw (hs.map (pair X))) ∧
      WordsAt v p.outR (hs.map fun t => (route R D t : ℤ))) :=
  (emitPairs_run lay ⟨args, Edge.tableAt_iff_words.mpr xs, Edge.rowAt_iff_words.mpr rs, hits⟩
    pos fit wide).result (fun _ _ r => ⟨r, r.words⟩)

variable {q : Middle.Bases} {a : Chronology.Layout u} {side : Fin u → Bool} {B : ℕ}

/-- All extra entry data other than the producer's existing hit buffer. -/
structure Extra (p : Bases) (X : Fin u → Vec n) (R : Fin u → ℕ) (h D : ℕ) (m : Mem) : Prop where
  args : Args p u n h D m
  table : Edge.TableAt m p.x X
  paths : ∀ i : Fin u, m (p.r+i.val) = (R i : ℤ)

theorem after_middle (result : Middle.Result q a side m) (base : p.hits = q.out)
    (lay : Layout W p u n (middlePass a side).out.length)
    (extra : Extra p X R (middlePass a side).out.length D m)
    (pos : 0 < D) (fit : Widths w b X R) (wide : payload w b D ≤ W.width) :
    let hs := (middlePass a side).out
    Runs W emitPairs m (ticks n hs.length) (writes p n hs.length) (Result p X R hs D w b) :=
  emitPairs_run lay ⟨extra.args, extra.table, extra.paths, base.symm ▸ result.wordsAt⟩ pos fit wide

theorem after_root (result : RootPass.Result q a side B m) (base : p.hits = q.out)
    (lay : Layout W p u n (rootPass a side B).out.length)
    (extra : Extra p X R (rootPass a side B).out.length D m)
    (pos : 0 < D) (fit : Widths w b X R) (wide : payload w b D ≤ W.width) :
    let hs := (rootPass a side B).out
    Runs W emitPairs m (ticks n hs.length) (writes p n hs.length) (Result p X R hs D w b) :=
  emitPairs_run lay ⟨extra.args, extra.table, extra.paths, base.symm ▸ result.out⟩ pos fit wide

#print axioms Result.words
#print axioms words_run
#print axioms after_middle
#print axioms after_root

end CVPRelease.EmitPairs
