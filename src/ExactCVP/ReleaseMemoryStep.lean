import ExactCVP.ReleaseStep
import ExactCVP.ReleaseAddress

/-! # Full simulation of indirect load and indirect store, including cleanup liability -/
namespace CVPRelease.Transfer
open LinftySVP.Algorithm
open CVPRelease.Guest CVPRelease.Simulation
variable {H G : Program} {base F : ℕ} {z : Mark} {s : State}

private theorem writer_address {g u m : Memory} {xs : List ℕ} {op : Instr}
    {a k c pc : ℕ} {v : ℤ} (h : Address.Ready H pc F g xs m op a v u k c) :
    addressBits a ≤ instructionCost g op := by
  rcases h.operands with ⟨i, rfl, _⟩ | ⟨i, b, rfl, rfl, _⟩
  · change _ ≤ 1 + addressBits a + addressBits i + bits (g i) + bits (g (g i).toNat)
    omega
  · change _ ≤ 1 + addressBits i + addressBits b + bits (g i) + bits (g b)
    have := pointer_bits_bound (g i)
    omega

private theorem finish {op : Instr} {a k c : ℕ} {v : ℤ} {u : Memory}
    (h : Inv G base F z s) (live : z.guest.halted = false)
    (fetch : G[z.guest.pc]? = some op)
    (ready : Address.Ready H s.pc F z.guest.mem z.journal s.mem op a v u k c)
    (steps : k ≤ 10) : Realizes H G base F z s 1 := by
  obtain ⟨t, path, pc, running, _, elapsed, regs, image, frame, _⟩ :=
    ready.complete h.high s rfl rfl h.live
  have guest := (run_one G z.guest).trans (ready.guest_step live rfl fetch)
  refine one_deterministic (xs:=z.journal ++ [a]) guest path (by omega)
    ⟨⟨h.high, running, ?_, regs, image⟩,frame,?_,?_⟩
  · change t.pc = location base G (z.guest.pc+1)
    rw [h.location_next live fetch, pc]
  · simp
  · have idx : z.guest.pc < G.length := (List.getElem?_eq_some_iff.mp fetch).choose
    have ph : addressBits s.pc ≤ addressBits (boundary base G.length) := by
      rw [h.pc_live live fetch]
      exact Nat.size_le_size (Nat.add_le_add_left (Nat.mul_le_mul_left stride idx.le) base)
    have cj : addressBits z.journal.length ≤ addressBits (z.journal.length+1) :=
      Nat.size_le_size (Nat.le_succ _)
    have logged := Heap.logBits_snoc_le F z.journal a
    have addr := writer_address ready
    have charged := ready.totalCost_le
    change t.time + logBits F (z.journal++[a]) + 64 * z.guest.time ≤
      s.time + logBits F z.journal +
        64 * (z.guest.time + instructionCost z.guest.mem op) +
        1 * price F base G.length (z.journal.length+1)
    unfold price
    omega

theorem load_step {d a : ℕ}
    (pl : Placed H base (Compile.program base G)) (h : Inv G base F z s)
    (live : z.guest.halted = false) (fetch : G[z.guest.pc]? = some (.load d a)) :
    Realizes H G base F z s 1 := by
  have code : Placed H s.pc (Address.prepareLoad s.pc d a ++ logWrite) := by
    rw [h.pc_live live fetch]
    exact Compile.here pl fetch
  exact finish h live fetch (Address.load_ready code h.high h.regs h.image)
    (by rw [Address.prepareFuel_eq]; split <;> decide)

theorem store_step {a b : ℕ}
    (pl : Placed H base (Compile.program base G)) (h : Inv G base F z s)
    (live : z.guest.halted = false) (fetch : G[z.guest.pc]? = some (.store a b)) :
    Realizes H G base F z s 1 := by
  have code : Placed H s.pc (Address.prepareStore s.pc a b ++ logWrite) := by
    rw [h.pc_live live fetch]
    exact Compile.here pl fetch
  exact finish h live fetch (Address.store_ready code h.high h.regs h.image)
    (by rw [Address.prepareFuel_eq]; split <;> decide)

end CVPRelease.Transfer
