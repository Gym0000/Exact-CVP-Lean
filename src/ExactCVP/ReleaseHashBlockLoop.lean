import ExactCVP.ReleaseHashBlockSetup
import ExactCVP.ReleaseHashBlockBody

/-! # The full countdown and conversion of the three completed planes to WordsAt -/

namespace CVPRelease.HashBlock

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPRelease.Edge (ExactRun)

variable {N P B D r l target base dst : ℕ} {rhs : ℤ} {x : Block N}
  {W : Window} {m u : Memory}

variable {hN : 0 < N} {q : Walk.Query P} {j : ℕ}

theorem TripleAt.control {k : Fin (P*P)} (h : TripleAt dst q k m) (lo : 256 < dst) :
    TripleAt dst q k (m.update ctl 1) :=
  ⟨(OutStream.transfer_keep _ (by omega)).trans h.first,
   (OutStream.transfer_keep _ (by omega)).trans h.second,
   (OutStream.transfer_keep _ (by omega)).trans h.third⟩

/-- Apartness within each plane and across all three planes, even when
the current and previously completed offsets are adjacent. -/
theorem TripleAt.keep {k a : Fin (P*P)} (h : TripleAt dst q k m)
    (lo : 256 < dst) (ne : k.val ≠ a.val) (fr : SameOutside (passWrites dst P a.val) m u) :
    TripleAt dst q k u := by
  refine ⟨(fr _ ?_).trans h.first, (fr _ ?_).trans h.second, (fr _ ?_).trans h.third⟩ <;>
    rw [mem_passWrites] <;> omega

/-- No assumptions on the unfinished prefix of any plane. -/
structure Filling (hN : 0 < N) (x : Block N) (P base dst D r l target : ℕ) (rhs : ℤ)
    (j : ℕ) (m : Memory) : Prop where
  ready : Ready x P base dst D r l target rhs m
  count : m 30 = (j : ℤ)
  done : ∀ k : Fin (P*P), j ≤ k.val → TripleAt dst (input hN x P D r l target rhs) k m

theorem Filling.control (h : Filling hN x P base dst D r l target rhs j m)
    (lay : Layout W N P base dst) :
    Filling hN x P base dst D r l target rhs j (m.update ctl 1) := by
  have fr := (SameOutside.refl (loopWrites dst P) m).update (loop_control ..) 1
  exact ⟨h.ready.keep lay fr, (OutStream.transfer_keep _ (by decide)).trans h.count,
    fun k hk => (h.done k hk).control lay.dstLow⟩

theorem Filling.step (s : Filling hN x P base dst D r l target rhs (j+1) m)
    (lay : Layout W N P base dst) (fit : N ≤ P) (h : Widths x P D r l target rhs B)
    (hb : HashBounds W P D r l B) (hj : j < P*P) :
    ∃ u, ExactRun W body m u 43 (loopWrites dst P) ∧
      Filling hN x P base dst D r l target rhs j u := by
  let a : Fin (P*P) := ⟨j, hj⟩
  obtain ⟨u, one, count, triple⟩ := body_exact lay s.ready h hb hN fit a s.count
  have step := one.enlarge (pass_subset dst a)
  refine ⟨u, step, s.ready.keep lay step.frame, count, ?_⟩
  intro k hk
  by_cases he : k.val = j
  · have eq : k = a := Fin.ext he
    rw [eq]
    exact triple
  · exact (s.done k (by omega)).keep lay.dstLow he one.frame

/-- Exact cost including the initial guard, every back edge and the exit. -/
theorem loop_exact (start : Filling hN x P base dst D r l target rhs (P*P) m)
    (lay : Layout W N P base dst) (fit : N ≤ P) (h : Widths x P D r l target rhs B)
    (hb : HashBounds W P D r l B) :
    ∃ u, ExactRun W (.whilePos r[30] body) m u (P*P*(43+3)+3) (loopWrites dst P) ∧
      Filling hN x P base dst D r l target rhs 0 u ∧ u ctl = 1 :=
  ExactRun.countdown (r := r[30]) (b := body) (ticks := 43)
    (I := Filling hN x P base dst D r l target rhs) lay.room (loop_control ..) lay.square
    (fun _ _ inv => inv.count) (fun _ _ inv => inv.control lay)
    (fun _ _ hj inv => inv.step lay fit h hb hj) start

theorem rows_of_flat {p : ℕ} {A : Spec.Edge P}
    (flat : ∀ k : Fin (P*P), m (p+k.val) = A k.divNat k.modNat) :
    WordsAt m p (Spec.rows A) :=
  Edge.tableAt_iff_words.mp (Edge.tableAt_iff_flat.mpr flat : Edge.TableAt m p A)

theorem fields_of_triples (ptr : m 202 = (dst : ℤ)) (len : m 203 = (OutStream.zwtCount P : ℤ))
    (dim : m dst = (P : ℤ)) (triples : ∀ k : Fin (P*P), TripleAt dst q k m) :
    BlockABI.Fields m dst q :=
  ⟨ptr, len, OutStream.zwt_data q.1 q.2.1 q.2.2 dim
    (rows_of_flat fun k => (triples k).first)
    (rows_of_flat fun k => (triples k).second)
    (rows_of_flat fun k => (triples k).third)⟩

theorem Filling.fields (h : Filling hN x P base dst D r l target rhs 0 m) :
    BlockABI.Fields m dst (input hN x P D r l target rhs) :=
  fields_of_triples h.ready.stream h.ready.length h.ready.header (fun k => h.done k (Nat.zero_le _))

/-- Public postcondition with the resident request, all input words,
the two stream registers, output data and exact loop exit state. -/
structure Complete (hN : 0 < N) (x : Block N) (P base dst D r l target : ℕ)
    (rhs : ℤ) (m : Memory) : Prop where
  fields : BlockABI.Fields m dst (input hN x P D r l target rhs)
  encoded : BlockABI.Encoded m base x
  request : BlockABI.Request m N P base dst D r l target rhs
  stopped : m 30 = 0
  control : m ctl = 1

/-- The structured execution carries exact steps, the final frame, and
a write-prefix proof for every placement of the fixed text. -/
theorem program_exact (hN : 0 < N) (hp : 2 ≤ P) (fit : N ≤ P) (hd : 0 < D)
    (enc : BlockABI.Encoded m base x) (req : BlockABI.Request m N P base dst D r l target rhs)
    (lay : Layout W N P base dst) (h : Widths x P D r l target rhs B)
    (hw : width B ≤ W.width) :
    ∃ u, ExactRun W program m u (ticks P) (writes dst P) ∧
      Complete hN x P base dst D r l target rhs u := by
  obtain ⟨s, init, ready, count⟩ := setup_exact lay fit ⟨enc, req⟩ h hw
  have first : Filling hN x P base dst D r l target rhs (P*P) s :=
    ⟨ready, count, fun k hk => False.elim (Nat.not_le_of_gt k.isLt hk)⟩
  obtain ⟨u, loop, done, ctrl⟩ := loop_exact first lay fit h (h.hash hp hd hw)
  exact ⟨u, init.seq (loop.enlarge (loop_subset ..)), done.fields, done.ready.inputs.encoded,
    done.ready.inputs.request, done.count, ctrl⟩

end CVPRelease.HashBlock

#print axioms CVPRelease.HashBlock.loop_exact
#print axioms CVPRelease.HashBlock.fields_of_triples
#print axioms CVPRelease.HashBlock.program_exact
