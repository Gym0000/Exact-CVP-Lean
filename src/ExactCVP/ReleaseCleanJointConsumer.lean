import ExactCVP.ReleaseCleanJointAdjacent

/-! # Reading entry memory and consuming the actual correction survivors -/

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

open Edge (tableView rowView)
open ParityKeys (rowsAt rowsAt_length)

/-- No coefficient list, score function, score bound or winner count is
required from the caller. All three integer arrays come from memory. -/
theorem from_memory (l : Layout W B c dst u m n) (args : Represent.Args B u m n s.mem)
    (saved : Saved c dst s.mem) (wide : width c (Represent.dataWidth s.mem B u m n) m n ≤ W.width)
    (scale : Scaled A t c.e (tableView s.mem B.matrix m n) (rowView s.mem B.target m))
    (qpos : 0 < c.q) (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) :
    let X := tableView s.mem B.matrix m n
    let V := rowView s.mem B.target m
    let xs := rowsAt s.mem B.source u n
    ∃ z k, Placed W (s.pc+320) B c dst A t X V xs P s z k ∧
      k ≤ ticks c u m n ∧ TrimRAM.readRows n z.mem = answer c A t xs ∧
      z.time ≤ s.time + timeBound c u m n W.width (max W.hi (s.pc+320)).size := by
  have lay : Layout W B c dst (rowsAt s.mem B.source u n).length m n := by
    rwa [rowsAt_length]
  obtain ⟨z, k, h⟩ := placed lay ⟨args.input, saved⟩ args.input.fits
    (by rwa [rowsAt_length]) scale qpos live code le_rfl
  exact ⟨z, k, h, by simpa only [rowsAt_length] using h.steps, h.result.trimmed.read,
    by simpa only [rowsAt_length] using h.charge le_rfl⟩

/-- The correction parameter is independent of the margin denominator. -/
def corrected (c : Params) (A : Basis m n) (t : Fin m → ℚ) (r : ℚ)
    (us raw : List (Coeff n)) :=
  CleanList.survivors A t us raw (CleanList.cap A c.d r)

variable {us raw : List (Coeff n)} {r : ℚ}

theorem consumer_run {v : Mem}
    (l : Layout W B c dst (corrected c A t r us raw).length m n)
    (input : Input B c dst X V (corrected c A t r us raw) v)
    (fit : Represent.Fits w X V (corrected c A t r us raw))
    (wide : width c w m n ≤ W.width) (scale : Scaled A t c.e X V) (qpos : 0 < c.q) :
    let xs := CleanList.survivors A t us raw (CleanList.cap A c.d r)
    let ys := CleanList.program A t r (margin c) c.d c.a us raw
    Runs W text v (ticks c xs.length m n) (writes B c dst A t X V xs) (fun y =>
      Result v B c dst A t X V xs y ∧ TrimRAM.readRows n y = ys ∧
      y 41 = (ys.length : ℤ) ∧ Edge.TableAt y dst ys.get ∧
      TrimRAM.readRows n y = Lists.finish A t r (margin c) c.d c.a us raw) := by
  apply (run l input fit wide scale qpos).result
  intro y _ h
  exact ⟨h, h.trimmed.read, h.trimmed.length, h.trimmed.dense,
    h.trimmed.read.trans (CleanList.program_eq ..)⟩

/-- The caller supplies the physical table at the correction boundary.
The charged interval begins there and includes the checked dense copy. -/
theorem consumer (l : Layout W B c dst (corrected c A t r us raw).length m n)
    (input : Input B c dst X V (corrected c A t r us raw) s.mem)
    (fit : Represent.Fits w X V (corrected c A t r us raw))
    (wide : width c w m n ≤ W.width) (scale : Scaled A t c.e X V) (qpos : 0 < c.q)
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) (limit : s.pc+320 ≤ L) :
    let xs := CleanList.survivors A t us raw (CleanList.cap A c.d r)
    let ys := CleanList.program A t r (margin c) c.d c.a us raw
    ∃ z k, Placed W L B c dst A t X V xs P s z k ∧
      TrimRAM.readRows n z.mem = ys ∧ z.mem 41 = (ys.length : ℤ) ∧
      WordsAt z.mem dst (List.ofFn (fun j : Fin (ys.length*n) => ys.get j.divNat j.modNat)) ∧
      TrimRAM.readRows n z.mem = Lists.finish A t r (margin c) c.d c.a us raw ∧
      z.time ≤ s.time + timeBound c xs.length m n W.width (max W.hi L).size := by
  obtain ⟨z, k, h⟩ := placed l input fit wide scale qpos live code limit
  have out := h.result.trimmed
  exact ⟨z, k, h, out.read, out.length, h.result.words,
    out.read.trans (CleanList.program_eq ..), h.charge le_rfl⟩

#print axioms from_memory
#print axioms consumer_run
#print axioms consumer

end CVPRelease.CleanJoint
