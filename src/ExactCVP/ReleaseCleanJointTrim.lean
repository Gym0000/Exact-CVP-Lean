import ExactCVP.ReleaseCleanJointGather

/-! # Paid handoff to minimum, closed threshold and checked row copy -/

namespace CVPRelease.CleanJoint

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU,
  run → execute, bits → bitCount, addressBits → addrBits
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open Split (IntTable)
open Spec (Basis Coeff)
open Represent (Bases Scaled ids ids_le)
open CleanList (representatives)
open TrimRAM (Params)
open Edge (ExactRun)

variable {W : Window} {B : Bases} {c : Params} {m n u k w dst : ℕ}
  {X : IntTable m n} {V : Fin m → ℤ} {xs : List (Coeff n)}
  {A : Basis m n} {t : Fin m → ℚ} {s y v z : Mem}

open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → opWrite

variable {ys : List (Coeff n)}

theorem trim_safe (l : TrimRAM.TableLayout W c B.dest dst ys.length n w)
    (bounds : TrimRAM.Bounds c (values X V ys) w)
    (h : Scored B c dst X V ys s) :
    safeBlock W trimOps s := by
  have r := l.toLayout
  have room := r.room
  have wo := r.one
  have wa : addrBits c.a ≤ (W.env 0).width := r.budget.rank.mono (Nat.le_add_right ..)
  have wd : addrBits c.d ≤ (W.env 0).width := r.budget.rank.mono (by unfold Params.exp; omega)
  have wide : w ≤ (W.env 0).width := by have := r.words; omega
  have we := bounds.e.trans wide
  have wb := bounds.b.trans wide
  have wq := bounds.q.trans wide
  have wk : addrBits ys.length ≤ (W.env 0).width := address_word r.count
  have ws : addrBits c.scores ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans r.scoreEnd)
  have wi : addrBits c.ids ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans r.idsEnd)
  have wz : addrBits dst ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans l.dstEnd)
  simp [trimOps, safeBlock, safeOp, Named.Op.lower, instr, evalOp, operands, memoryAddresses,
    Finsupp.update_apply, h.saved.a, h.saved.d, h.saved.e, h.saved.b, h.saved.q,
    h.count, h.pointer, h.saved.ids, h.saved.dest, wo, wa, wd, we, wb, wq, wk, ws, wi, wz]
  omega

/-- All eleven fields of the trim descriptor are now installed. -/
theorem trim_setup (l : TrimRAM.TableLayout W c B.dest dst ys.length n w)
    (bounds : TrimRAM.Bounds c (values X V ys) w)
    (h : Scored B c dst X V ys s) :
    ∃ y, ExactRun W (block trimOps) s y 10 trimRegs ∧
      TrimRAM.Input c (values X V ys) y ∧ TrimRAM.Rows B.dest dst ys.get y := by
  have wr : writesIn trimRegs trimOps s := by
    simp [trimOps, trimRegs, writesIn, Named.Op.lower, opWrite]
  have path := ExactRun.ofBlock trimOps (trim_safe l bounds h) wr
  have keep (j : ℕ) (hi : 220 < j) := path.frame j (by
    simp only [trimRegs, Finset.mem_insert, Finset.mem_singleton]
    omega)
  refine ⟨_, path, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    (path.frame 211 (by decide)).trans h.stride,
    (path.frame 214 (by decide)).trans h.source, ?_, ?_⟩
  · simp [trimOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, h.count]
  · simp [trimOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, h.pointer]
  · intro i
    have := l.toLayout.scoreHigh
    exact (keep _ (by omega)).trans (h.scores i)
  · simp [trimOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, h.saved.a]
  · simp [trimOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, h.saved.d]
  · simp [trimOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, h.saved.e]
  · simp [trimOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, h.saved.b]
  · simp [trimOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, h.saved.q]
  · simp [trimOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, h.saved.ids]
  · simp [trimOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, h.saved.dest]
  · intro i j
    have := l.srcHigh
    exact (keep _ (by omega)).trans (h.rows i j)

abbrev Trimmed (B : Bases) (c : Params) (dst : ℕ) (A : Basis m n) (t : Fin m → ℚ)
    (X : IntTable m n) (V : Fin m → ℤ) (xs : List (Coeff n)) :=
  TrimRAM.Result c B.dest dst A t (margin c) (representatives A t xs)
    (values X V (representatives A t xs))

theorem finish_run (l : Layout W B c dst xs.length m n) (fit : Represent.Fits w X V xs)
    (wide : width c w m n ≤ W.width) (scale : Scaled A t c.e X V) (qpos : 0 < c.q)
    (h : Scored B c dst X V (representatives A t xs) s) :
    Runs W finishText s (finishTicks c (values X V (representatives A t xs)) n)
      (finishWrites c dst (values X V (representatives A t xs)) n)
      (Trimmed B c dst A t X V xs) := by
  have lay := l.trim (winner_count scale xs) wide
  obtain ⟨bounds, coeff⟩ := trim_bounds scale fit
  obtain ⟨a, setup, input, rows⟩ := trim_setup lay bounds h
  obtain ⟨_, path, out⟩ := TrimRAM.trim_exact lay input bounds rows coeff
  exact ((setup.enlarge Finset.subset_union_left).seq
    (path.enlarge Finset.subset_union_right)).runs (out.result (metric scale qpos _))

def rate (c : Params) (m n : ℕ) :=
  Represent.rate m n + 34 + (16*n + 5*c.exp + 32)

def ticks (c : Params) (u m n : ℕ) := (u+1)*rate c m n

theorem tick_bound {j : ℕ} (hk : k ≤ u) (hj : j ≤ u) (f : Fin j → ℤ) :
    scoredTicks u m n k + finishTicks c f n ≤ ticks c u m n := by
  have hr := (Represent.ticksFor_le (m := m) (n := n) hk).trans (Represent.ticks_le ..)
  have ht := (TrimRAM.tick_bound c f n).trans
    (Nat.mul_le_mul_right (16*n + 5*c.exp + 32) (Nat.add_le_add_right hj 1))
  rw [ticks, rate, Nat.mul_add, Nat.mul_add, scoredTicks, gatherTicks,
    DistinctRows.gather_rate, finishTicks]
  omega

theorem trim_run (l : Layout W B c dst xs.length m n) (input : Input B c dst X V xs s)
    (fit : Represent.Fits w X V xs) (wide : width c w m n ≤ W.width)
    (scale : Scaled A t c.e X V) (qpos : 0 < c.q) :
    Runs W text s (ticks c xs.length m n) (writes B c dst A t X V xs)
      (Trimmed B c dst A t X V xs) := by
  have first := scored_run l input fit wide scale
  have path := first.seq (fun _ _ h => finish_run l fit wide scale qpos h)
  exact path.mono (Finset.Subset.refl _)
    (tick_bound (ids_le xs) (winner_count scale xs) _) (fun _ _ h => h)

#print axioms trim_setup
#print axioms finish_run
#print axioms ticks
#print axioms tick_bound
#print axioms trim_run

end CVPRelease.CleanJoint
