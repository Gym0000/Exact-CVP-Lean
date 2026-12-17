import ExactCVP.ReleaseLeafPortsPath

/-! # A placed deterministic call with a cubic bit-cost envelope -/

namespace CVPRelease.LeafPorts

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open EndLeaf (Request)

open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)

/-- A single polynomial covers the price of the local operations, jumps
at the actual PC, and the number of iterations of the length counter. -/
def fee (B : ℕ) := (1 + 3*B + (B+1)^2) * (29+7*B)

namespace Params

variable {x : Params} {T pc B : ℕ} {P : Program} {s z : State}

/-- The first free address also bounds every address read. -/
def radius (x : Params) (T pc : ℕ) := x.width T + x.a.free.size + pc.size + 9

theorem word_le (h : x.radius T pc ≤ B) :
    ((x.W T).env (pc+35)).width ≤ B := by
  have l := sum_bits pc 35
  have : Nat.size 35 = 6 := rfl
  change x.width T + (max x.a.free (pc+35)).size + 2 ≤ B
  unfold radius at h
  rcases le_total x.a.free (pc+35) with lo | lo
  · rw [max_eq_right lo]
    omega
  · rw [max_eq_left lo]
    omega

theorem polynomial (pos : 0 < T) (h : x.radius T pc ≤ B) :
    ticks T ≤ 29+7*B ∧ ((x.W T).env (pc+35)).width ≤ B ∧
    (x.W T).unit (pc+35) * ticks T ≤ fee B := by
  have w := word_le h
  have fuel : ticks T ≤ 29+7*B := by
    have := PickTicket.clog_le_size pos
    unfold radius width at h
    unfold ticks
    omega
  refine ⟨fuel,w,Nat.mul_le_mul ?_ fuel⟩
  rw [MatVec.price_eq]
  change (x.W T).width + addressBits (max (x.W T).hi (pc+35)) + 2 ≤ B at w
  exact Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) _)

/-- All statements hold for this same entry and exit, including the read
trace, all effective writes and the exact instruction price trace. -/
structure Execution (x : Params) (T B : ℕ) (P : Program) (s z : State) : Prop where
  paid : PickRow.Charged (x.W T) P text s z (ticks T) (ticks T) (fee B) writes
  observed : Ticket.Executed P writes s (ticks T) (x.reads T)
  out : x.Output T z.mem
  fuel : ticks T ≤ 29+7*B
  words : ((x.W T).env (s.pc+35)).width ≤ B

theorem Execution.exit_pc (e : x.Execution T B P s z) : z.pc = s.pc+35 :=
  e.paid.pc

theorem Execution.prefix (e : x.Execution T B P s z) :
    PrefixBounds P s (ticks T) x.a.free B ∧
    TapeRAM.PrefixSafe P s (ticks T) (fee B) writes ∧
    ∀ i < ticks T, ∀ v ∈ (run P i s).support, s.pc ≤ v.pc ∧ v.pc < z.pc := by
  refine ⟨?_, EndLeaf.prefix_safe e.paid, fun _ hi _ hv => EndLeaf.first_return e.paid hi hv⟩
  exact e.paid.bounds.mono le_rfl e.words

/-- No upper bound on the program size or the initial memory. Only the
local fragment and the binary length of its entry point are relevant. -/
theorem placed {tab : Suffix.Table x.N} (b : x.Fit) (ne : 0 < x.N)
    (pos : 0 < Suffix.total tab) (h : x.Regs s.mem)
    (cells : PickRow.Cumulative tab x.a.sums s.mem)
    (bound : x.radius (Suffix.total tab) s.pc ≤ B)
    (live : s.halted = false) (code : At P s.pc (image s.pc)) :
    ∃ z, x.Execution (Suffix.total tab) B P s z := by
  obtain ⟨u,f,out⟩ := path b ne pos h cells
  obtain ⟨z,mem,ret⟩ := PickRow.returning live f.steps f.frame f.prefixIn
  obtain ⟨fuel,words,rate⟩ := polynomial pos bound
  exact ⟨z,ret.charge clean le_rfl rate code,f.trace P s rfl live code,mem.symm ▸ out,fuel,words⟩

end Params

#print axioms fee
#print axioms Params.radius
#print axioms Params.polynomial
#print axioms Params.Execution.prefix
#print axioms Params.placed

end CVPRelease.LeafPorts
