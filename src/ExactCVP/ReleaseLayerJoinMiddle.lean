import ExactCVP.ReleaseLayerJoinEmit

/-! # Complete middle pass, with both physical join points -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem

namespace CVPRelease.LayerJoin
open RouteKeysRAM (Table)
open Edge (ExactRun)

variable {W : Window} {a : Table} {p : Buffers} {N k j : ℕ} {m u y v : Mem}
  {xs : List (Fin a.u)} {b d : Text} {E F : Finset ℕ}

theorem append (f : ExactRun W b m u k E) (g : ExactRun W d u v j F) :
    ExactRun W (.seq b d) m v (k+j) (E ∪ F) :=
  (f.enlarge Finset.subset_union_left).seq (g.enlarge Finset.subset_union_right)

def middleBudget (a : Table) := a.clock + (a.radixBits*(65*a.u+27)+70*a.u+24)

noncomputable def middleSteps (a : Table) (k : ℕ) := k + (14 + EmitPairs.ticks a.n (hits a).length)

/-- k is the producer's actual number of machine steps. The witnesses
u and y are successive return memories, before and after the adapter. -/
structure MiddlePath (W : Window) (a : Table) (p : Buffers) (N : ℕ) (xs : List (Fin a.u))
    (m u y v : Mem) (k : ℕ) : Prop where
  producer : ExactRun W RouteKeysRAM.withMiddle m u k (beforeMiddle a p)
  bound : k ≤ middleBudget a
  built : Middle.Built (p.scan a) a.keys p.ids a.key (Radix.passes a.key xs a.radixBits) a.side u
  suffix : Finish W a p N (hits a) adapter 14 u y v

/-- In particular the hit count comes from the scan at u, before the
emitter uses register 22 for its own constant three. -/
theorem middle_path (l : MiddleSpace W a p N) (h : Entry a p N xs m) :
    ∃ u y v k, MiddlePath W a p N xs m u y v k := by
  obtain ⟨u,k,steps,le,built,fr,pre⟩ := RouteKeysRAM.middle_run l.keys h.input h.stream
    l.scan (RouteKeysRAM.pairs l.keys l.idsFit) l.idTmp rfl h.args.hits h.args.temp
  have same := l.before_free.keep fr
  have input := same.input h.input
  have answer := built.answers.physical
  have moves := adapter_exact l input (same.args h.args) answer.count
  obtain ⟨y,v,suffix⟩ := finish (hs := hits a) l.toSpace (hits_le a)
    input answer.wordsAt moves
  exact ⟨u,y,v,k,⟨steps,fr,pre⟩,le,built,suffix⟩

theorem MiddlePath.exact (r : MiddlePath W a p N xs m u y v k) :
    ExactRun W middle m v (middleSteps a k) (middleWrites a p) :=
  append r.producer r.suffix.exact

theorem MiddlePath.steps_le (r : MiddlePath W a p N xs m u y v k) :
    middleSteps a k ≤ middleTicks a :=
  Nat.add_le_add r.bound (Nat.add_le_add_left (emit_mono a.n (hits_le a)) _)

/-- The raw chronological ID list and both output columns are observations
of a single memory. The trigger order is independent of the input permutation. -/
structure MiddleResult (a : Table) (p : Buffers) (N : ℕ) (m v : Mem) : Prop where
  kept : Preserved a m v
  input : RouteKeysRAM.Input a v
  args : Descriptors p N v
  emitted : Emitted a p N (hits a) v
  triples : WordsAt v p.hits (Middle.words (hits a))
  output : Stored p (Peel.step a.M (Shear.order a.d a.m) (rows a) N a.j) v
  trace : Chronology.Trace a.key a.side (List.finRange a.u) (hits a)
  triggers : (hits a).Pairwise (fun l r => l.1 < r.1)
  unique : ((hits a).map fun t => a.key t.1).Nodup

theorem MiddlePath.result (r : MiddlePath W a p N xs m u y v k)
    (l : MiddleSpace W a p N) (h : Entry a p N xs m) : MiddleResult a p N m v := by
  have kept := l.free.keep r.exact.frame
  have e := r.suffix.result
  have answer := r.built.answers
  exact ⟨kept,kept.input h.input,kept.args h.args,e,e.input.triples,stored e,
    answer.trace,answer.triggers,answer.distinct⟩

/-- Every triple uses the first occurrence on each side of its key.
The trigger is the later of these two original occurrences. -/
theorem MiddleResult.first (r : MiddleResult a p N m v) (i : Fin (hits a).length) :
    let z := (hits a).get i
    let d := Middle.byHome a.key
    Middle.Triple v (p.hits+3*i.val) z ∧ Chronology.Legal a.key a.side z ∧
      Middle.earliest d a.side (d.addr z.1) false = some z.2.1 ∧
      Middle.earliest d a.side (d.addr z.1) true = some z.2.2 := by
  have mem := List.get_mem (hits a) i
  exact ⟨r.emitted.input.read i,(r.trace.valid _ mem).2,
    Middle.hit_first (Middle.byHome a.key) a.side _ mem⟩

/-- A composable run from the unprocessed resident table. The whole write
prefix uses the actual triple and output lengths, even for zero hits. -/
theorem middle_run (l : MiddleSpace W a p N) (h : Entry a p N xs m) :
    Runs W middle m (middleTicks a) (middleWrites a p) (MiddleResult a p N m) := by
  obtain ⟨u,y,v,k,r⟩ := middle_path l h
  exact ⟨v,middleSteps a k,r.exact.steps,r.steps_le,r.result l h,r.exact.frame,r.exact.writes⟩

end CVPRelease.LayerJoin
