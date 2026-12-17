import ExactCVP.ReleaseTapeRAMCall

/-!
# Read and write effects of physical instructions

A store reads its pointer and value, never the old destination. A load
reads its pointer and the effective source. Jump targets are code addresses.
-/

namespace CVPRelease.TapeRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

def sources (m : LinftySVP.Algorithm.Memory) : Instr → List ℕ
  | .add _ a b | .sub _ a b | .mul _ a b | .ediv _ a b | .emod _ a b
  | .store a b => [a, b]
  | .load _ a => [a, (m a).toNat]
  | .jmpPos a _ => [a]
  | .const .. | .randBit .. | .halt => []

/-- Agreement on the listed sources suffices for the effective address,
all operands and the actual bit-time charge. -/
theorem sources_sound {m v : LinftySVP.Algorithm.Memory} {i : Instr}
    (eq : ∀ a ∈ sources m i, v a = m a) :
    operands v i = operands m i ∧ memoryAddresses v i = memoryAddresses m i ∧
    writeTarget v i = writeTarget m i ∧ instructionCost v i = instructionCost m i := by
  cases i <;> simp [sources] at eq <;>
    simp_all [operands, memoryAddresses, writeTarget, instructionCost, FasterSVP.RAM.Instr.cost]

def Reads (R : Finset ℕ) (m : LinftySVP.Algorithm.Memory) (i : Instr) : Prop :=
  ∀ a ∈ sources m i, a ∈ R

def Accesses (P : LinftySVP.Algorithm.Program) (s : LinftySVP.Algorithm.State) (k : ℕ)
    (R W : Finset ℕ) : Prop :=
  AtSteps P k s (Reads R) ∧ WritePrefix P s k W

def readsIn (R : Finset ℕ) : Ops → LinftySVP.Algorithm.Memory → Prop
  | [], _ => True
  | op :: ops, m =>
    let o := op.lower bank 0
    Reads R m o.instruction ∧ readsIn R ops (o.eval m false)

variable {P : LinftySVP.Algorithm.Program} {s u : LinftySVP.Algorithm.State}
  {w : Window} {k j r target : ℕ} {R W R' W' : Finset ℕ} {ops : Ops}

theorem atSteps_one {ok : LinftySVP.Algorithm.Memory → Instr → Prop} {i : Instr}
    (fetch : P[s.pc]? = some i) (hi : ok s.mem i) : AtSteps P 1 s ok := by
  intro n hn x hx _ op h
  obtain rfl := Nat.lt_one_iff.mp hn
  obtain rfl : x = s := (PMF.mem_support_pure_iff ..).mp hx
  obtain rfl := Option.some.inj (h.symm.trans fetch)
  exact hi

theorem atSteps_join {ok : LinftySVP.Algorithm.Memory → Instr → Prop}
    (path : run P k s = PMF.pure u)
    (first : AtSteps P k s ok) (rest : AtSteps P j u ok) : AtSteps P (k+j) s ok := by
  intro n hn x hx live op fetch
  by_cases early : n < k
  · exact first _ early x hx live op fetch
  rw [show n = k + (n-k) by omega, run_add, path, PMF.pure_bind] at hx
  exact rest (n-k) (by omega) x hx live op fetch

theorem block_reads (safe : safeBlock w ops s.mem) (h : readsIn R ops s.mem)
    (live : s.halted = false) (placed : At P s.pc (image (block ops) s.pc)) :
    AtSteps P ops.length s (Reads R) := by
  induction ops generalizing s with
  | nil => intro n hn; exact (Nat.not_lt_zero n hn).elim
  | cons op ops ih =>
    let c := Deterministic.atom ctl (op.lower bank 0) safe.1
    have step1 : run P 1 s = PMF.pure (c.result s) := c.correct P s live placed.first
    have fetch : P[s.pc]? = some (op.lower bank 0).instruction := by
      have head : At P s.pc (fragment ctl (.atom (op.lower bank 0)) s.pc) := placed.first
      simpa [fragment, locations, Event.instruction] using head 0 (by simp [Stmt.size])
    rw [List.length_cons, Nat.add_comm]
    exact atSteps_join step1 (atSteps_one fetch h.1)
      (ih (s := c.result s) safe.2.2 h.2 rfl placed.second)

namespace Accesses

theorem block_access (safe : safeBlock w ops s.mem) (rd : readsIn R ops s.mem)
    (wr : writesIn W ops s.mem) (live : s.halted = false)
    (placed : At P s.pc (image (block ops) s.pc)) :
    Accesses P s ops.length R W :=
  ⟨block_reads safe rd live placed, prefixIn_block ops safe wr P s rfl live placed⟩

theorem mono (h : Accesses P s k R W) (hr : R ⊆ R') (hw : W ⊆ W') :
    Accesses P s k R' W' :=
  ⟨fun n hn x hx live i fetch a ha => hr (h.1 n hn x hx live i fetch a ha),
    writePrefix_mono h.2 hw⟩

theorem join (path : run P k s = PMF.pure u) (first : Accesses P s k R W)
    (rest : Accesses P u j R W) : Accesses P s (k+j) R W :=
  ⟨atSteps_join path first.1 rest.1, writePrefix_append path first.2 rest.2⟩

theorem branch {α : Type} {μ : PMF α} {f : α → LinftySVP.Algorithm.State}
    (path : run P k s = μ.map f) (first : Accesses P s k R W)
    (next : ∀ a, Accesses P (f a) j R W) : Accesses P s (k+j) R W := by
  refine ⟨?_, Pilot.B.drawWritePrefix_map path first.2 (fun a => (next a).2)⟩
  intro n hn x hx live op fetch
  by_cases early : n < k
  · exact first.1 _ early x hx live op fetch
  rw [show n = k + (n-k) by omega, run_add, path, PMF.bind_map] at hx
  obtain ⟨a, _, ha⟩ := (PMF.mem_support_bind_iff ..).mp hx
  exact (next a).1 (n-k) (by omega) x ha live op fetch

theorem test (jump : P[s.pc]? = some (.jmpPos r target)) (hr : r ∈ R) :
    Accesses P s 1 R W :=
  ⟨atSteps_one jump (by simp [Reads, sources, hr]), Pilot.B.drawJump_writes jump⟩

theorem edge (live : s.halted = false)
    (placed : At P s.pc [.const ctl 1, .jmpPos ctl target])
    (hr : ctl ∈ R) (hw : ctl ∈ W) : Accesses P s 2 R W := by
  have fst : P[s.pc]? = some (.const ctl 1) := by simpa using placed 0 (by simp)
  have snd : P[(constState s ctl 1).pc]? = some (.jmpPos ctl target) := by
    simpa [constState, FasterSVP.RAM.State.advance] using placed 1 (by simp)
  have init : run P 1 s = PMF.pure (constState s ctl 1) := by
    rw [run_one, step_const _ _ _ _ live fst]
  exact ⟨atSteps_join init (atSteps_one fst (by simp [Reads, sources]))
    (atSteps_one snd (by simp [Reads, sources, hr])), Pilot.B.drawTransfer_writes live placed hw⟩

end Accesses

def tapeReads := arguments ∪ descriptors ∪ writerRegs
def packReads (p L : ℕ) := arguments ∪ Draw.writes ∪ rg p L
def numberReads (p L : ℕ) := tapeReads ∪ packReads p L

theorem header_access {L : ℕ} (top : 258 + L ≤ w.hi) (len : s.mem 0 = (L : ℤ))
    (live : s.halted = false) (placed : At P s.pc (image (block headerOps) s.pc)) :
    Accesses P s 3 {0, 201} arguments :=
  Accesses.block_access (header_ok top len).safe
    (by simp [headerOps, readsIn, Reads, sources, Named.Op.lower, Op.instruction])
    (header_ok top len).writes live placed

theorem descriptor_access {p L : ℕ} (high : 257 < p) (top : p + L ≤ w.hi)
    (args : Args s.mem p L) (live : s.halted = false)
    (placed : At P s.pc (image (block descriptorOps) s.pc)) :
    Accesses P s 2 {200, 201, 208} descriptors :=
  Accesses.block_access (descriptor_ok high top args).safe
    (by simp [descriptorOps, readsIn, Reads, sources, Named.Op.lower, Op.instruction])
    (descriptor_ok high top args).writes live placed

end CVPRelease.TapeRAM
