import ExactCVP.ReleaseResidueRAMFront

/-! An exact description of all indirect stores, on the trace used for pricing. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.ResidueRAM

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {n p H src dst i j : ℕ} {w : Window} {m u : LinftySVP.Algorithm.Memory}
    {x : Tape n H}

variable {P : LinftySVP.Algorithm.Program} {s z v : LinftySVP.Algorithm.State}

variable {q : ℕ → LinftySVP.Algorithm.State} {ops : ℕ → LinftySVP.Algorithm.Instr}

def storeTick (p : ℕ) (x : Tape n H) (i : Fin n) := startTicks p x + 8*i.val + 2

/-- Every coordinate has a unique store tick. No other store occurs. -/
structure Stores (p dst : ℕ) (x : Tape n H) (q : ℕ → LinftySVP.Algorithm.State)
    (ops : ℕ → LinftySVP.Algorithm.Instr) : Prop where
  exactTimes : ∀ j < ticks p x, ∀ a b, ops j = .store a b ↔
    a = 21 ∧ b = 24 ∧ ∃ i : Fin n, j = storeTick p x i
  values : ∀ i : Fin n, (q (storeTick p x i)).mem 21 = ((dst+i.val : ℕ) : ℤ) ∧
    (q (storeTick p x i)).mem 24 = ((Residue.paddedDraw n p H 1 x i).val : ℤ)

theorem storeTick_lt (p : ℕ) (x : Tape n H) (i : Fin n) : storeTick p x i < ticks p x := by
  rw [storeTick, split_clock]
  omega

theorem storeTick_order (p : ℕ) (x : Tape n H) : StrictMono (storeTick p x) := by
  intro a b h
  unfold storeTick
  have : a.val < b.val := h
  omega

namespace Execution

variable (f : Execution w P s z p src dst x)
    (tr : Trace P s z (ticks p x) w.hi (dataWidth w) q ops)
include f tr

theorem test (hi : i ≤ n) :
    (q (startTicks p x + 8*i)).pc = s.pc+49 ∧
    Cursor (q (startTicks p x + 8*i)).mem p (dst+i) (n-i) (accepted p x / p^i) := by
  induction i with
  | zero =>
    obtain ⟨pc, c, _⟩ := f.first_test tr
    simpa using And.intro pc c
  | succ i ih =>
    obtain ⟨pc, c⟩ := ih (by omega)
    rw [show n-i = n-(i+1)+1 by omega] at c
    obtain ⟨free, abi⟩ := f.bounds.free (dst+i) (by omega) (by omega)
    obtain ⟨next, cur, _⟩ := tr.round f.loop_code (by rw [split_clock]; omega) pc c free abi
    rw [show startTicks p x + 8*(i+1) = startTicks p x + 8*i + 8 by omega,
      pow_succ, ← Nat.div_div_eq_div_mul]
    exact ⟨next, cur⟩

theorem round_store (i : Fin n) :
    (q (storeTick p x i)).mem 21 = ((dst+i.val : ℕ) : ℤ) ∧
    (q (storeTick p x i)).mem 24 = ((Residue.paddedDraw n p H 1 x i).val : ℤ) ∧
    ∀ r < 8, ops (startTicks p x+8*i.val+r) = .store 21 24 ↔ r = 2 := by
  obtain ⟨pc, c⟩ := f.test tr i.isLt.le
  rw [show n-i.val = n-(i.val+1)+1 by omega] at c
  obtain ⟨free, abi⟩ := f.bounds.free (dst+i.val) (by omega) (by omega)
  rw [padded_val]
  exact (tr.round f.loop_code (by rw [split_clock]; omega) pc c free abi).2.2

theorem store_index (hj : j < ticks p x) (hit : ops j = .store 21 24) :
    ∃ i : Fin n, j = storeTick p x i := by
  rw [split_clock] at hj
  by_cases before : j < startTicks p x
  · exact False.elim ((f.first_test tr).2.2 j before hit)
  by_cases after : startTicks p x+8*n ≤ j
  · obtain ⟨pc, c⟩ := f.test tr (le_refl n)
    have off : (q (startTicks p x+8*n)).mem 22 = 0 := by rw [c.left, Nat.sub_self]; rfl
    have skip := tr.exit f.loop_code (by rw [split_clock]) pc off
      (j-(startTicks p x+8*n)) (by omega)
    rw [Nat.add_sub_of_le after] at skip
    contradiction
  let i : Fin n := ⟨(j-startTicks p x)/8, by omega⟩
  have idx : i.val = (j-startTicks p x)/8 := rfl
  have eq : j = startTicks p x + 8*i.val + (j-startTicks p x)%8 := by omega
  have inRound := (f.round_store tr i).2.2 ((j-startTicks p x)%8) (by omega)
  rw [← eq] at inRound
  exact ⟨i, eq.trans (congrArg _ (inRound.mp hit))⟩

theorem stores : Stores p dst x q ops := by
  refine ⟨?_, fun i => ⟨(f.round_store tr i).1, (f.round_store tr i).2.1⟩⟩
  intro j hj a b
  constructor
  · intro hit
    have ok := (tr.paid j hj).2.1
    rw [hit, allowed, Bool.and_eq_true] at ok
    obtain rfl : a = 21 := Nat.eq_of_beq_eq_true ok.1
    obtain rfl : b = 24 := Nat.eq_of_beq_eq_true ok.2
    exact ⟨rfl, rfl, f.store_index tr hj hit⟩
  · rintro ⟨rfl, rfl, i, rfl⟩
    exact ((f.round_store tr i).2.2 2 (by decide)).mpr rfl

end Execution

#print axioms storeTick
#print axioms storeTick_order
#print axioms Execution.stores

end CVPRelease.ResidueRAM
