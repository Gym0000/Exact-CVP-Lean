import ExactCVP.ReleaseCleanSetupInstall

/-! # Returning from the unmodified cutoff, including setup -/

namespace CVPRelease.CleanSetup

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU,
  run → execute, bits → bitCount, addressBits → addrBits
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open Split (IntTable)
open Spec (Basis Coeff)
open Represent (Scaled Phase phase_run)
open CleanList (representatives)

variable {D : Descriptor} {m n u w L k : ℕ} {W : Window}
  {X : IntTable m n} {V : Fin m → ℤ} {xs : List (Coeff n)}
  {A : Basis m n} {t : Fin m → ℚ} {v y : Mem} {s z : CPU} {P : Prog}

def margin (D : Descriptor) : ℚ := (D.b : ℚ) / D.q
def rawRows (D : Descriptor) (A : Basis m n) (t : Fin m → ℚ) (xs : List (Coeff n)) :=
  CleanList.trim A t (margin D) (representatives A t xs)
def answer (D : Descriptor) (A : Basis m n) (t : Fin m → ℚ) (xs : List (Coeff n)) :=
  CleanList.checked D.a D.d (rawRows D A t xs)

structure Output (D : Descriptor) (u : ℕ) (ys : List (Coeff n)) (v : Mem) : Prop where
  count : v 41 = (ys.length : ℤ)
  address : v 218 = (dst D u n : ℤ)
  rows : TrimRAM.readRows n v = ys
  dense : Edge.TableAt v (dst D u n) ys.get
  next : v 248 = (nextFree D u n : ℤ)

theorem Output.words {ys : List (Coeff n)} (h : Output D u ys v) :
    WordsAt v (dst D u n) (List.ofFn (fun j : Fin (ys.length*n) => ys.get j.divNat j.modNat)) :=
  Edge.rowAt_iff_words.mp (Edge.tableAt_iff_flat.mp h.dense)

abbrev Joint (W : Window) (L : ℕ) (D : Descriptor) (A : Basis m n) (t : Fin m → ℚ)
    (X : IntTable m n) (V : Fin m → ℤ) (xs : List (Coeff n)) :=
  CleanJoint.Placed W L (bases D xs.length n) (params D xs.length n) (dst D xs.length n)
    A t X V xs

def exactTicks (D : Descriptor) (u m n : ℕ) :=
  setupTicks n + CleanJoint.ticks (params D u n) u m n

noncomputable def exactWrites (D : Descriptor) (A : Basis m n) (t : Fin m → ℚ)
    (X : IntTable m n) (V : Fin m → ℤ) (xs : List (Coeff n)) :=
  setupRegs ∪ CleanJoint.writes (bases D xs.length n) (params D xs.length n)
    (dst D xs.length n) A t X V xs

theorem exact_run (h : High D xs.length m n) (bound : nextFree D xs.length n ≤ W.hi)
    (input : Input D X V xs v) (fit : Represent.Fits w X V xs)
    (wide : CleanJoint.width (params D xs.length n) w m n ≤ W.width)
    (scale : Scaled A t D.e X V) (qpos : 0 < D.q) :
    Runs W exactText v (exactTicks D xs.length m n) (exactWrites D A t X V xs)
      (Output D xs.length (answer D A t xs)) := by
  apply (setup_run h bound input wide).seq
  rintro y _ ⟨ready, next⟩
  apply (CleanJoint.run (h.layout bound) ready fit wide scale qpos).result
  intro b _ out
  exact ⟨out.trimmed.length, out.trimmed.physical.input.dest, out.trimmed.read,
    out.trimmed.dense, (out.kept.protectedRegs 248 (by decide) (by decide)).trans next⟩

structure ExactPlaced (W : Window) (L : ℕ) (D : Descriptor) (A : Basis m n) (t : Fin m → ℚ)
    (X : IntTable m n) (V : Fin m → ℤ) (xs : List (Coeff n)) (P : Prog) (s z : CPU) (k : ℕ) :
    Prop where
  phase : Phase W L exactText P s z k (exactTicks D xs.length m n) (exactWrites D A t X V xs)
  parts : ∃ y i j, k = i+j ∧ Phase W L setup P s y i (setupTicks n) setupRegs ∧
    Ready D X V xs y.mem ∧ y.mem 248 = (nextFree D xs.length n : ℤ) ∧
    Joint W L D A t X V xs P y z j
  out : Output D xs.length (answer D A t xs) z.mem

theorem setup_placed (h : High D xs.length m n) (bound : nextFree D xs.length n ≤ W.hi)
    (input : Input D X V xs s.mem)
    (wide : CleanJoint.width (params D xs.length n) w m n ≤ W.width)
    (live : s.halted = false) (code : AtPC P s.pc (exactProgram s.pc)) (lim : s.pc+356 ≤ L) :
    ∃ y i, Phase W L setup P s y i (setupTicks n) setupRegs ∧
      Ready D X V xs y.mem ∧ y.mem 248 = (nextFree D xs.length n : ℤ) ∧
      AtPC P y.pc (CleanJoint.program y.pc) ∧ y.pc+320 ≤ L := by
  change AtPC P s.pc (codeAt ctl (lowered (.seq setup CleanJoint.text)) s.pc) at code
  obtain ⟨y, i, step, ready, next⟩ := phase_run (setup_run h bound input wide) live code.first
    (L := L) (by rw [setup_size]; omega)
  have pc : y.pc = s.pc+36 := step.path.pc
  exact ⟨y, i, step, ready, next, step.next code, by omega⟩

theorem join_exact {mid : CPU} {i j : ℕ}
    (live : s.halted = false) (code : AtPC P s.pc (exactProgram s.pc))
    (first : Phase W L setup P s mid i (setupTicks n) setupRegs)
    (ready : Ready D X V xs mid.mem) (next : mid.mem 248 = (nextFree D xs.length n : ℤ))
    (last : Joint W L D A t X V xs P mid z j) :
    ExactPlaced W L D A t X V xs P s z (i+j) := by
  have p := last.phase.path
  have second : Phase W L CleanJoint.text P mid z j
      (CleanJoint.ticks (params D xs.length n) xs.length m n)
      (CleanJoint.writes (bases D xs.length n) (params D xs.length n) (dst D xs.length n)
        A t X V xs) :=
    ⟨last.phase.trace, last.steps, p.path, p.pc, p.live, p.span, p.time,
      p.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ last.steps) _),
      p.frame, p.prefixIn, p.writes, p.prefixFrame⟩
  have out := last.result
  exact ⟨first.join second live code, ⟨mid, i, j, rfl, first, ready, next, last⟩,
    out.trimmed.length, out.trimmed.physical.input.dest, out.trimmed.read, out.trimmed.dense,
    (out.kept.protectedRegs 248 (by decide) (by decide)).trans next⟩

theorem exact_placed (h : High D xs.length m n) (bound : nextFree D xs.length n ≤ W.hi)
    (input : Input D X V xs s.mem) (fit : Represent.Fits w X V xs)
    (wide : CleanJoint.width (params D xs.length n) w m n ≤ W.width)
    (scale : Scaled A t D.e X V) (qpos : 0 < D.q)
    (live : s.halted = false) (code : AtPC P s.pc (exactProgram s.pc)) (lim : s.pc+356 ≤ L) :
    ∃ z k, ExactPlaced W L D A t X V xs P s z k := by
  obtain ⟨mid, i, first, ready, next, linked, room⟩ := setup_placed h bound input wide live code lim
  obtain ⟨z, j, last⟩ := CleanJoint.placed (h.layout bound) ready fit wide scale qpos
    first.path.live linked room
  exact ⟨z, i+j, join_exact live code first ready next last⟩

#print axioms exact_run
#print axioms setup_placed
#print axioms join_exact
#print axioms exact_placed

end CVPRelease.CleanSetup
