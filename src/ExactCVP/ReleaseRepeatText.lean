import ExactCVP.ReleaseRepeatCode

/-!
# Fixed deterministic texts between calls

Each block has a library certificate for its actual operands. Its price is
calculated from the opcode charges in the successive memories. The window
used in the certificate imposes no condition on unused caller words.
-/
namespace CVPRelease.Repeat

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose Guest

def setupOps : Ops :=
  [.const ⟨216, by decide⟩ 0, .add ⟨217, by decide⟩ ⟨218, by decide⟩ ⟨216, by decide⟩,
   .const ⟨221, by decide⟩ 0, .const ⟨222, by decide⟩ 1]

def reloadOps : Ops :=
  [.add ⟨228, by decide⟩ ⟨219, by decide⟩ ⟨221, by decide⟩]

def updateOps : Ops :=
  [.add ⟨216, by decide⟩ ⟨216, by decide⟩ ⟨229, by decide⟩,
   .sub ⟨217, by decide⟩ ⟨217, by decide⟩ ⟨222, by decide⟩]

def compareOps : Ops :=
  [.add ⟨223, by decide⟩ ⟨216, by decide⟩ ⟨216, by decide⟩,
   .sub ⟨223, by decide⟩ ⟨223, by decide⟩ ⟨218, by decide⟩, .const ⟨229, by decide⟩ 1]

def rejectOps : Ops := [.const ⟨229, by decide⟩ 0]

theorem fragments (pc : ℕ) :
    fragment ctl (lowered (block setupOps)) pc = setup ∧
    fragment ctl (lowered (block reloadOps)) pc = reload ∧
    fragment ctl (lowered (block updateOps)) pc = update ∧
    fragment ctl (lowered (block compareOps)) pc = compareVotes ∧
    fragment ctl (lowered (block rejectOps)) pc = reject :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- An exact clock calculation in addition to the library bound. -/
def Certified (os : Ops) (m : Memory) (E : Finset ℕ) (cost : ℕ) (post : Memory → Prop) : Prop :=
  ∃ w : Window, safeBlock w os m ∧ PrefixIn (block os) m os.length E ∧
    Runs w (block os) m os.length E post ∧ Install.bill os m = cost

variable {os : Ops} {m : Memory} {E : Finset ℕ} {cost : ℕ} {post : Memory → Prop}
  {H : Program} {s : State} {L p c r : ℕ} {b : Bool}

theorem certify (det : ∀ op ∈ os, ∀ d, op.lower bank 0 ≠ .fairBit d)
    (writes : writesIn E os m) (effect : post (evalBlock os m)) (bill : Install.bill os m = cost) :
    Certified os m E cost post := by
  obtain ⟨w, safe⟩ := Address.block_window os m det
  exact ⟨w, safe, prefixIn_block os safe writes, Runs.block os safe writes effect, bill⟩

theorem Certified.exec (h : Certified os s.mem E cost post) (live : s.halted = false)
    (place : Placed H s.pc (fragment ctl (lowered (block os)) s.pc)) :
    ∃ t : State, Clear.Path H s t os.length cost E ∧
      t.pc = s.pc + (lowered (block os)).size ∧ post t.mem ∧ SameOutside E s.mem t.mem := by
  obtain ⟨_, safe, _, cert, price⟩ := h
  obtain ⟨t, path, ht, pc, out, fr, pre, time⟩ := Install.block_exec safe cert live place
  rw [price] at time
  exact ⟨t, ⟨path, ht, time, pre⟩, pc, out, fr⟩

def setupCost (L : ℕ) := 53 + addressBits L

def updateCost (c r : ℕ) (b : Bool) :=
  51 + addressBits c + b.toNat + addressBits r

def compareCost (L c : ℕ) :=
  60 + 2 * addressBits c + addressBits (2*c) + addressBits L

def margin (L c : ℕ) : ℤ := ↑(2*c : ℕ) - ↑L

theorem setup_runs (rounds : m 218 = L) :
    Certified setupOps m {216,217,221,222} (setupCost L)
      (fun u => u 216 = 0 ∧ u 217 = L ∧ u 221 = 0 ∧ u 222 = 1) := by
  apply certify
  · intro op hop d
    simp only [setupOps, List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl <;> intro h <;> cases h
  · simp [setupOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [setupOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, rounds]
  · simp [setupOps, Install.bill, Named.Op.lower, Op.eval, Op.instruction,
      instructionCost, FasterSVP.RAM.Instr.cost, Finsupp.update_apply, rounds]
    change 9 + (25 + addressBits L + 0 + (9 + 10)) = _
    unfold setupCost
    omega

theorem reload_runs (ptr : m 219 = p) (zero : m 221 = 0) :
    Certified reloadOps m {228} (25 + addressBits p) (fun u => u 228 = p) := by
  apply certify
  · intro op hop d
    obtain rfl := List.mem_singleton.mp hop
    intro h
    cases h
  · simp [reloadOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [reloadOps, evalBlock, Named.Op.lower, Op.eval, ptr, zero]
  · simp [reloadOps, Install.bill, Named.Op.lower, Op.instruction, instructionCost,
      FasterSVP.RAM.Instr.cost, ptr, zero]
    rfl

theorem word_nat (b : Bool) : Verdict.word b = (b.toNat : ℤ) := by cases b <;> rfl

theorem update_runs (count : m 216 = c) (left : m 217 = ↑(r+1 : ℕ))
    (one : m 222 = 1) (bit : m 229 = Verdict.word b) :
    Certified updateOps m {216,217} (updateCost c (r+1) b)
      (fun u => u 216 = Vote.addVote c b ∧ u 217 = r) := by
  apply certify
  · intro op hop d
    simp only [updateOps, List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl <;> intro h <;> cases h
  · simp [updateOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [updateOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      count, left, bit, word_nat, one, Vote.addVote]
  · simp [updateOps, Install.bill, Named.Op.lower, Op.eval, Op.instruction,
      instructionCost, FasterSVP.RAM.Instr.cost, Finsupp.update_apply, count, left, bit,
      word_nat, one]
    change 25 + addressBits c + addressBits b.toNat +
      (25 + addressBits (r+1) + 1) = _
    have hb : addressBits b.toNat = b.toNat := by cases b <;> rfl
    unfold updateCost
    omega

theorem compare_runs (count : m 216 = c) (rounds : m 218 = L) :
    Certified compareOps m {223,229} (compareCost L c)
      (fun u => u 223 = margin L c ∧ u 229 = 1) := by
  have dbl : (c : ℤ) + c = ↑(2*c : ℕ) := by omega
  apply certify
  · intro op hop d
    simp only [compareOps, List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl <;> intro h <;> cases h
  · simp [compareOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [compareOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      count, rounds, margin, two_mul]
  · simp [compareOps, Install.bill, Named.Op.lower, Op.eval, Op.instruction,
      instructionCost, FasterSVP.RAM.Instr.cost, Finsupp.update_apply, count, rounds]
    rw [dbl]
    change 25 + addressBits c + addressBits c +
      (25 + addressBits (2*c) + addressBits L + 10) = _
    unfold compareCost
    omega

theorem reject_runs (m : Memory) : Certified rejectOps m {229} 9 (fun u => u 229 = 0) := by
  apply certify
  · intro op hop d
    obtain rfl := List.mem_singleton.mp hop
    intro h
    cases h
  · simp [rejectOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [rejectOps, evalBlock, Named.Op.lower, Op.eval]
  · rfl

#print axioms setupOps
#print axioms reloadOps
#print axioms updateOps
#print axioms compareOps
#print axioms rejectOps
#print axioms Certified.exec
#print axioms setup_runs
#print axioms reload_runs
#print axioms update_runs
#print axioms compare_runs
#print axioms reject_runs

end CVPRelease.Repeat
