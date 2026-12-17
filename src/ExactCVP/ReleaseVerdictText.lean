import ExactCVP.ReleaseVerdictCode

/-!
# Fixed library text and exact charges for the readback

The library window is an existential witness for this finite execution.
There is no bound on the initial scratch contents. The clock calculation
uses the successive memories, including the actual signed input words.
-/

namespace CVPRelease.Verdict

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Guest

def fetchOps : Ops :=
  let base : Fin 256 := ⟨220, by decide⟩
  let ptr : Fin 256 := ⟨225, by decide⟩
  let header : Fin 256 := ⟨226, by decide⟩
  let tag : Fin 256 := ⟨227, by decide⟩
  [.const ptr 0, .add ptr base ptr, .load header ptr,
   .const ptr 2, .add ptr base ptr, .load tag ptr]

def compareOps : Ops :=
  let one : Fin 256 := ⟨222, by decide⟩
  let three : Fin 256 := ⟨223, by decide⟩
  let offset : Fin 256 := ⟨224, by decide⟩
  let header : Fin 256 := ⟨226, by decide⟩
  let tag : Fin 256 := ⟨227, by decide⟩
  let left : Fin 256 := ⟨228, by decide⟩
  let out : Fin 256 := ⟨229, by decide⟩
  [.const three 3, .const offset 2, .mul left three header, .sub left left offset,
   .ediv left one left, .const offset 5, .mul out three tag, .sub out out offset,
   .ediv out one out, .mul out left out]

def ops : Ops := fetchOps ++ compareOps
def text : Text := block ops

theorem text_fragment (pc : ℕ) : fragment ctl (lowered text) pc = readback := rfl
theorem text_coinFree : RSA.Machine.Primitives.coinFree (lowered text) = true := rfl
theorem ops_length : ops.length = 16 := rfl

theorem read_safe (m : Memory) : ∃ w, safeBlock w ops m := by
  apply Address.block_window
  intro op hop r
  simp only [ops, List.mem_append, fetchOps, compareOps, List.mem_cons, List.not_mem_nil,
    or_false] at hop
  rcases hop with (rfl | rfl | rfl | rfl | rfl | rfl) |
    (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> intro h <;> cases h

theorem read_writes (m : Memory) : writesIn readWrites ops m := by
  simp [ops, fetchOps, compareOps, writesIn, Named.Op.lower, Op.writeAddress, readWrites]

variable {P : Program} {pc F : ℕ} {g m : Memory} {xs : List ℕ}

noncomputable def fetched (m : Memory) (F : ℕ) (g : Memory) : Memory :=
  Address.readMem (Address.readMem m F 226 0 (g 0)) F 227 1 (g 1)

/-- The second load uses the image preserved by the first, even for a
malformed reply or an empty journal. -/
theorem fetch_returns (place : Placed P pc fetch) (hf : 257 ≤ F)
    (base : m 220 = F) (im : Image F g xs m) :
    Address.Returns P pc m (pc + 6) (fetched m F g) 6
      (Address.readCost F 0 (g 0) + Address.readCost F 1 (g 1)) {225, 226, 227} := by
  unfold fetch at place
  have first := Address.readDirect_returns (Address.placed_left place) (Or.inl rfl) hf base im
  have second := Address.readDirect_returns (Address.placed_right place) (Or.inr (Or.inl rfl))
    hf ((first.unchanged 220 (by decide)).trans base) (first.image hf im)
  have h := first.seq second
  rw [show ({225, 226} : Finset ℕ) ∪ {225, 227} = {225, 226, 227} by decide] at h
  exact h

/-- Identify the library evaluation and charge by running the same six
instructions under the direct-read and block semantics. -/
theorem fetch_effect (hf : 257 ≤ F) (base : m 220 = F) (im : Image F g xs m) :
    evalBlock fetchOps m = fetched m F g ∧
    Clear.blockCharge fetchOps m = Address.readCost F 0 (g 0) + Address.readCost F 1 (g 1) := by
  obtain ⟨w, safe⟩ := Address.block_window fetchOps m (by
    intro op hop r
    simp only [fetchOps, List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;> intro h <;> cases h)
  let s : State := init m
  have place : At fetch s.pc (fragment ctl (lowered (block fetchOps)) s.pc) := At.self fetch
  obtain ⟨t, path, _, _, mt, ct, _⟩ :=
    (fetch_returns (P := fetch) (pc := 0) (At.self fetch) hf base im).exec s rfl rfl rfl
  have clock := Clear.block_time (s := s) (ops := fetchOps) safe rfl place path
  obtain ⟨u, mu, _, _, span⟩ := Steps.block fetchOps safe s rfl
  have other : run fetch 6 s = PMF.pure u := (span fetch rfl place _ le_rfl).run
  have eq : t = u := (PMF.mem_support_pure_iff ..).mp (by
    rw [← other, path, PMF.mem_support_pure_iff])
  exact ⟨mu.symm.trans (eq ▸ mt), Nat.add_left_cancel (clock.symm.trans ct)⟩

theorem compare_result (one : m 222 = 1) :
    evalBlock compareOps m 226 = m 226 ∧ evalBlock compareOps m 227 = m 227 ∧
    evalBlock compareOps m 229 = word (Vote.observeCells (m 226) (m 227)) := by
  rw [← probe_product]
  simp [compareOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, one, probe]

theorem compare_charge (one : m 222 = 1) :
    Clear.blockCharge compareOps m = compareCost (m 226) (m 227) := by
  simp [compareOps, Clear.blockCharge, Named.Op.lower, Op.eval, Op.instruction,
    instructionCost, FasterSVP.RAM.Instr.cost, Finsupp.update_apply, one]
  change 11 + (11 + ((25 + 3 * (bits (m 226) + 1)) + ((25 + bits (3*m 226) + bits 2) +
    ((25 + 2 * (bits (3*m 226 - 2) + 1)) + (12 + ((25 + 3 * (bits (m 227) + 1)) +
    ((25 + bits (3*m 227) + bits 5) + ((25 + 2 * (bits (3*m 227 - 5) + 1)) +
    (25 + (bits (probe (m 226) 2) + 1) * (bits (probe (m 227) 5) + 1)))))))))) = _
  simp only [compareCost, probeCost, Nat.add_assoc]

theorem charge_append (a b : Ops) (m : Memory) :
    Clear.blockCharge (a ++ b) m =
      Clear.blockCharge a m + Clear.blockCharge b (evalBlock a m) := by
  induction a generalizing m with
  | nil => simp [Clear.blockCharge, evalBlock]
  | cons op a ih =>
    simp only [List.cons_append, Clear.blockCharge, evalBlock, ih, Nat.add_assoc]

/-- Both loaded operands are retained for inspection at the cleanup boundary. -/
theorem read_effect (hf : 257 ≤ F) (reg : Regs F xs.length m) (im : Image F g xs m) :
    evalBlock ops m 226 = g 0 ∧ evalBlock ops m 227 = g 1 ∧
    evalBlock ops m 229 = word (Vote.observe g) ∧
    Clear.blockCharge ops m = readCost F (g 0) (g 1) := by
  obtain ⟨ev, c⟩ := fetch_effect hf reg.1 im
  have cells : fetched m F g 222 = 1 ∧ fetched m F g 226 = g 0 ∧ fetched m F g 227 = g 1 := by
    simp [fetched, Address.readMem, Finsupp.update_apply, reg.2.2]
  obtain ⟨one, head, tag⟩ := cells
  have split : evalBlock ops m = evalBlock compareOps (evalBlock fetchOps m) := rfl
  rw [split, ops, charge_append, ev, c, compare_charge one, head, tag]
  obtain ⟨a, b, ans⟩ := compare_result one
  rw [head, tag] at ans
  exact ⟨a.trans head, b.trans tag, ans, rfl⟩

#print axioms text
#print axioms read_effect

end CVPRelease.Verdict
