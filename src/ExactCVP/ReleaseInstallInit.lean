import ExactCVP.ReleaseInvoke
import ExactCVP.Base

/-!
# Starting the physical input copy

The instruction count in a library Runs witness is existential. For a
straight block we recover the exact count from the return PC, together
with the sum of the actual operand charges at the successive memories.
-/

namespace CVPRelease.Install

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose CVPRelease.Guest


noncomputable section

/-- Sum the RAM charges along the memory path of a deterministic block. -/
def bill : Ops → Memory → ℕ
  | [], _ => 0
  | o :: os, m =>
    instructionCost m (o.lower bank 0).instruction + bill os ((o.lower bank 0).eval m false)

variable {w : Window} {H : Program} {s t : State} {k F p : ℕ} {x : List Bool}
    {m : Memory} {os : Ops} {E : Finset ℕ} {post : Memory → Prop}

theorem block_exact (safe : safeBlock w os s.mem) (live : s.halted = false)
    (atCode : At H s.pc (fragment ctl (lowered (block os)) s.pc))
    (hk : k ≤ os.length) (path : t ∈ (run H k s).support)
    (pc : t.pc = s.pc + (lowered (block os)).size) :
    k = os.length ∧ t.time = s.time + bill os s.mem := by
  induction os generalizing s k with
  | nil =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    obtain rfl := (PMF.mem_support_pure_iff ..).mp path
    exact ⟨rfl, rfl⟩
  | cons o os ih =>
    change t.pc = s.pc + (1 + (lowered (block os)).size) at pc
    change At H s.pc (fragment ctl (.seq (.atom (o.lower bank 0))
      (lowered (block os))) s.pc) at atCode
    cases k with
    | zero =>
      obtain rfl := (PMF.mem_support_pure_iff ..).mp path
      omega
    | succ k =>
      let first := Deterministic.atom ctl (o.lower bank 0) safe.1
      have step1 : run H 1 s = PMF.pure (first.result s) :=
        first.correct H s live atCode.first
      rw [Nat.add_comm k, run_add, step1, PMF.pure_bind] at path
      rw [← Nat.add_assoc] at pc
      obtain ⟨len, time⟩ := ih (s := first.result s) safe.2.2 rfl atCode.second
        (Nat.le_of_succ_le_succ hk) path pc
      refine ⟨congrArg Nat.succ len, ?_⟩
      rw [time, bill, ← Nat.add_assoc]
      rfl

/-- Use the library's actual prefix, frame and path at the given placement. -/
theorem block_exec (safe : safeBlock w os s.mem)
    (cert : Runs w (block os) s.mem os.length E post)
    (live : s.halted = false)
    (placed : Placed H s.pc (fragment ctl (lowered (block os)) s.pc)) :
    ∃ t : State, run H os.length s = PMF.pure t ∧ t.halted = false ∧
      t.pc = s.pc + (lowered (block os)).size ∧ post t.mem ∧
      SameOutside E s.mem t.mem ∧ WritePrefix H s os.length E ∧
      t.time = s.time + bill os s.mem := by
  obtain ⟨u, k, path, hk, hu, fr, pre⟩ := cert
  obtain ⟨t, hm, pc, ht, span⟩ := path s rfl
  have eq := (span H live placed _ le_rfl).run
  obtain ⟨rfl, time⟩ := block_exact safe live placed hk
    (by rw [eq, PMF.mem_support_pure_iff]) pc
  exact ⟨t, eq, ht live, pc, hm.symm ▸ hu, hm.symm ▸ fr, pre H s rfl live placed, time⟩

/-- Header and live, nonzero tags in the caller's buffer. -/
structure Source (p : ℕ) (x : List Bool) (m : Memory) : Prop where
  header : m p = (x.length : ℤ)
  tags : Pilot.B.Tagged m (p+1) x

theorem Source.read (h : Source p x m) (i : ℕ) (hi : i ≤ x.length) :
    m (p+i) = loadBits x i := by
  cases i with
  | zero => rw [Nat.add_zero, h.header, loadBits_header]
  | succ i =>
    have ix : i < x.length := hi
    rw [Nat.add_comm i 1, ← Nat.add_assoc, loadBits_bit x ⟨i, ix⟩]
    exact h.tags ⟨i, ix⟩

/-- Static separation and the two read-only pointer registers. -/
structure Layout (F p : ℕ) (x : List Bool) (m : Memory) : Prop where
  high : 257 ≤ F
  low : 257 ≤ p
  fits : p+1+x.length ≤ F
  base : m 220 = (F : ℤ)
  ptr : m 228 = (p : ℤ)
  source : Source p x m

/-- The header register also serves as the last logical index. -/
structure Cursor (F p : ℕ) (x : List Bool) (i : ℕ) (m : Memory)
    : Prop extends Layout F p x m where
  regs : Guest.Regs F i m
  last : m 226 = (x.length : ℤ)

/-- Only cells 221 through 227 and 229 may be clobbered below the bank. -/
def scratch : Finset ℕ := rg 221 7 ∪ {229}

@[simp] theorem mem_scratch {a : ℕ} :
    a ∈ scratch ↔ (221 ≤ a ∧ a < 228) ∨ a = 229 := by
  simp [scratch, or_comm]

theorem Layout.keep (h : Layout F p x m) {u : Memory}
    (fr : ∀ a < F, a ∉ scratch → u a = m a) : Layout F p x u := by
  have hF := h.high
  have hp := h.low
  have hn := h.fits
  refine ⟨hF, hp, hn, (fr _ (by omega) (by simp)).trans h.base,
    (fr _ (by omega) (by simp)).trans h.ptr, ?_, ?_⟩
  · exact (fr _ (by omega) (by rw [mem_scratch]; omega)).trans h.source.header
  · intro i
    exact (fr _ (by omega) (by rw [mem_scratch]; omega)).trans (h.source.tags i)

/-- A width envelope for the operands, with no bound on the rest of memory. -/
def win (F : ℕ) : Window := ⟨258, 3*F+1, 0, by decide⟩

theorem word {a : ℕ} (h : a ≤ 3*F+1) : bits (a : ℤ) ≤ ((win F).env 0).width :=
  address_word h

end

/-- Initialize the counter and one before either is read. Cache the length
by an indirect read from the source, including when that length is zero. -/
def initOps : Ops :=
  [.const ⟨221, by decide⟩ 0, .const ⟨222, by decide⟩ 1,
   .load ⟨226, by decide⟩ ⟨228, by decide⟩]

def initText : Text := block initOps

def initCode : Program := [.const 221 0, .const 222 1, .load 226 228]

theorem init_lower (pc : ℕ) : fragment ctl (lowered initText) pc = initCode := rfl

variable {H : Program} {s : State} {F p : ℕ} {x : List Bool} {m : Memory}

theorem init_safe (h : Layout F p x m) : safeBlock (win F) initOps m := by
  have hF := h.high
  have hp := h.low
  have hn := h.fits
  have hpw : addressBits p ≤ ((win F).env 0).width := word (F := F) (a := p) (by omega)
  have hnw : addressBits x.length ≤ ((win F).env 0).width := word (F := F) (a := x.length) (by omega)
  have one : bits (1 : ℤ) ≤ ((win F).env 0).width := word (a := 1) (by omega)
  have zero : bits (0 : ℤ) ≤ ((win F).env 0).width := Nat.zero_le _
  have low : p < (win F).hi := by change p < 3*F+1; omega
  have reg : 228 < (win F).hi := by change 228 < 3*F+1; omega
  simp [initOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, memoryAddresses,
    operands, Op.eval, Finsupp.update_apply, h.ptr, h.source.header,
    show p ≠ 221 by omega, show p ≠ 222 by omega, hpw, hnw, one, zero, low, reg]
  omega

theorem init_writes (m : Memory) : writesIn scratch initOps m := by
  simp [initOps, writesIn, Named.Op.lower, Op.writeAddress]

theorem init_prefix (h : Layout F p x m) : PrefixIn initText m 3 scratch :=
  prefixIn_block initOps (init_safe h) (init_writes m)

theorem init_runs (h : Layout F p x m) (clean : Clean F m) :
    Runs (win F) initText m 3 scratch (fun u => Cursor F p x 0 u ∧ Clean F u) := by
  have fr := evalBlock_frame (init_writes m)
  have keep := h.keep (fun a _ ha => fr a ha)
  refine Runs.block initOps (init_safe h) (init_writes m) ⟨⟨keep, ⟨keep.base, ?_, ?_⟩, ?_⟩, ?_⟩
  · simp [initOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply]
  · simp [initOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply]
  · have hp := h.low
    simp [initOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      h.ptr, show p ≠ 221 by omega, show p ≠ 222 by omega, h.source.header]
  · intro a ha
    have hF := h.high
    exact (fr a (by rw [mem_scratch]; omega)).trans (clean a ha)

theorem init_bill (h : Layout F p x m) :
    bill initOps m = 36 + addressBits p + addressBits x.length := by
  have hp := h.low
  change 9 + (10 + (17 + bits ((m.update 221 0 |>.update 222 1) 228) +
    bits ((m.update 221 0 |>.update 222 1) ((m.update 221 0 |>.update 222 1) 228).toNat) + 0)) = _
  simp [Finsupp.update_apply, h.ptr, show p ≠ 221 by omega, show p ≠ 222 by omega,
    h.source.header, show bits (p : ℤ) = addressBits p from rfl,
    show bits (x.length : ℤ) = addressBits x.length from rfl]
  omega

theorem init_exec (h : Layout F p x s.mem) (clean : Clean F s.mem)
    (live : s.halted = false) (placed : Placed H s.pc initCode) :
    ∃ t : State, run H 3 s = PMF.pure t ∧ t.halted = false ∧ t.pc = s.pc + 3 ∧
      (Cursor F p x 0 t.mem ∧ Clean F t.mem) ∧ SameOutside scratch s.mem t.mem ∧
      WritePrefix H s 3 scratch ∧ t.time = s.time + (36 + addressBits p + addressBits x.length) := by
  rw [← init_bill h]
  exact block_exec (init_safe h) (init_runs h clean) live placed

end CVPRelease.Install
