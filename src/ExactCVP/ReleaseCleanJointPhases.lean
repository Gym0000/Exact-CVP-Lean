import ExactCVP.ReleaseCleanJointCost

/-! # Execution spans and access logs in the calling program -/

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

open Represent (Phase phase_run phase_exact)
open Chunks (Follows)

variable {W : Window} {B : Bases} {c : Params} {m n u k w dst L i d : ℕ}
  {X : IntTable m n} {V : Fin m → ℤ} {xs : List (Coeff n)}
  {A : Basis m n} {t : Fin m → ℚ} {s y z : CPU} {P : Prog}

/-- From the exit of Represent through the second gather. The two
individual phases use the same intermediate CPU state as the access log. -/
structure GatherSpan (W : Window) (L : ℕ) (B : Bases) (c : Params) (dst : ℕ)
    (A : Basis m n) (t : Fin m → ℚ) (X : IntTable m n) (V : Fin m → ℤ)
    (xs : List (Coeff n)) (P : Prog) (s y : CPU) : Prop where
  phase : Phase W L gatherText P s y (gatherTicks (ids X V xs).length)
    (gatherTicks (ids X V xs).length) (gatherWrites c (ids X V xs).length)
  parts : ∃ b, Phase W L (block scoreOps) P s b 6 6 scoreRegs ∧
    Ready B c dst A t X V xs b.mem ∧ Follows P b (scoreLog B c X V xs) ∧
    Phase W L DistinctRows.gather P b y (DistinctRows.gatherTicks (ids X V xs).length 1)
      (DistinctRows.gatherTicks (ids X V xs).length 1)
      (DistinctRows.gatherWrites c.scores (ids X V xs).length 1)
  stores : (scoreLog B c X V xs).flatMap DistinctRows.stored =
    (representatives A t xs).map (ScoreRAM.score X V)
  scored : Scored B c dst X V (representatives A t xs) y.mem

theorem gather_placed {v : Mem} (l : Layout W B c dst xs.length m n)
    (fit : Represent.Fits w X V xs) (wide : width c w m n ≤ W.width)
    (scale : Scaled A t c.e X V) (first : First v B c dst A t X V xs s.mem)
    (live : s.halted = false) (code : AtPC P s.pc (codeAt ctl (lowered gatherText) s.pc))
    (limit : s.pc+32 ≤ L) :
    ∃ y, GatherSpan W L B c dst A t X V xs P s y := by
  change AtPC P s.pc (codeAt ctl (lowered (.seq (block scoreOps) DistinctRows.gather)) s.pc)
    at code
  obtain ⟨_, link, h⟩ := score_setup l first
  obtain ⟨b, setup, rfl⟩ := phase_exact link le_rfl live code.first
    (L := L) (by change s.pc+6 ≤ L; omega)
  have pc : b.pc = s.pc+6 := setup.path.pc
  obtain ⟨_, path, access, scored⟩ := gather_exact l fit wide scale h
  have next := setup.next code
  obtain ⟨y, endStep, rfl⟩ := phase_exact path le_rfl setup.path.live next
    (L := L) (by change b.pc+26 ≤ L; omega)
  exact ⟨y, setup.join endStep live code,
    ⟨b, setup, h, access P b rfl setup.path.live next, endStep⟩, score_stores scale B xs, scored⟩

/-- The trim log starts at the exit of the ten paid register operations. -/
structure FinishSpan (W : Window) (L : ℕ) (B : Bases) (c : Params) (dst : ℕ)
    (A : Basis m n) (t : Fin m → ℚ) (X : IntTable m n) (V : Fin m → ℤ)
    (xs : List (Coeff n)) (P : Prog) (y z : CPU) : Prop where
  phase : let f := values X V (representatives A t xs)
    Phase W L finishText P y z (finishTicks c f n) (finishTicks c f n) (finishWrites c dst f n)
  parts : let ys := representatives A t xs
    let f := values X V ys
    ∃ b, Phase W L (block trimOps) P y b 10 10 trimRegs ∧
      TrimRAM.Input c f b.mem ∧ TrimRAM.Rows B.dest dst ys.get b.mem ∧
      Follows P b (TrimRAM.trimLog c B.dest dst f ys.get) ∧
      Phase W L TrimRAM.trimText P b z (TrimRAM.ticks c f n) (TrimRAM.ticks c f n)
        (TrimRAM.footprint c f dst n)
  stores : let ys := representatives A t xs
    let f := values X V ys
    ScoreRAM.stores (TrimRAM.trimLog c B.dest dst f ys.get) =
      TrimRAM.idStores c (TrimRAM.survivors c f) ++ TrimRAM.rowStores dst ys.get (TrimRAM.selected c f)
  out : Trimmed B c dst A t X V xs z.mem

theorem finish_placed (l : Layout W B c dst xs.length m n)
    (fit : Represent.Fits w X V xs) (wide : width c w m n ≤ W.width)
    (scale : Scaled A t c.e X V) (qpos : 0 < c.q)
    (h : Scored B c dst X V (representatives A t xs) y.mem)
    (live : y.halted = false) (code : AtPC P y.pc (codeAt ctl (lowered finishText) y.pc))
    (limit : y.pc+93 ≤ L) :
    ∃ z, FinishSpan W L B c dst A t X V xs P y z := by
  change AtPC P y.pc (codeAt ctl (lowered (.seq (block trimOps) TrimRAM.trimText)) y.pc) at code
  have lay := l.trim (winner_count scale xs) wide
  obtain ⟨bounds, coeff⟩ := trim_bounds scale fit
  obtain ⟨_, link, input, rows⟩ := trim_setup lay bounds h
  obtain ⟨b, setup, rfl⟩ := phase_exact link le_rfl live code.first
    (L := L) (by change y.pc+10 ≤ L; omega)
  have pc : b.pc = y.pc+10 := setup.path.pc
  have next := setup.next code
  have obs := TrimRAM.trim_accesses lay input bounds rows coeff P b rfl setup.path.live next
  obtain ⟨_, path, out⟩ := TrimRAM.trim_exact lay input bounds rows coeff
  obtain ⟨z, done, rfl⟩ := phase_exact path le_rfl setup.path.live next
    (L := L) (by rw [TrimRAM.size]; omega)
  exact ⟨z, setup.join done live code, ⟨b, setup, input, rows, obs, done⟩,
    TrimRAM.trim_stores .., out.result (metric scale qpos _)⟩

#print axioms gather_placed
#print axioms finish_placed

end CVPRelease.CleanJoint
