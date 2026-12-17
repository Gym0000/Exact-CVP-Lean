import ExactCVP.ReleasePickLoopSite

/-! # Excluding any second arrival within a candidate iteration -/

namespace CVPRelease.PickLoop

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open CVP.Parameters (ell)
open PickScan
open ExpLoop (Exact)

open LinftySVP.Algorithm (run_add)
open GaussRAM (PriceTrace)
variable {m n i j H : ℕ} {a : Fin m → Fraction} {d : Arrays} {p : Fraction}
  {W : Window} {u v : Memory} {xs : Fin m → ℚ} {s : ℚ}

variable {entry y z : State} {P : Program} {k T L t : ℕ} {q : ℕ → State} {op : ℕ → Instr}

private theorem tail_checked :
    VarianceRAM.checked (CenterRAM.image (.seq PickScan.pair select)) = true := rfl

/-- From the arrival at pair through the end of the comparison, execution
stays in the interval beginning at the pair entry. -/
theorem tail_inside (site : CallAt P entry y a d p xs s n k)
    (sep : Apart d m writes) (hx : ∀ r, Represents (a r) (xs r)) (hs : Represents p s)
    (code : At P entry.pc (fragment ctl (lowered text) entry.pc)) (hk : k < Pick.count n)
    (lo : callClock xs s n k ≤ t) (hi : t+2 < guardClock xs s n (k+1))
    {x : State} (mem : x ∈ (run P t entry).support) : entry.pc+31 ≤ x.pc := by
  have loopAt : At P (entry.pc+25)
      (fragment ctl (.whilePos 46 (lowered visit)) (entry.pc+25)) := code.second
  have tailAt : At P y.pc (fragment ctl (lowered (.seq PickScan.pair select)) y.pc) := by
    rw [site.site]
    exact loopAt.whileParts.2.2.1.second
  obtain ⟨w, call, ⟨out, _⟩, fr, _⟩ := call_exact (tight ..) hk sep hx hs site.args
  obtain ⟨control, best⟩ := after_call site.counters site.previous fr
  obtain ⟨_, sel, _⟩ := select_exact (room_of_layout (a := a) (p := p) (d := d)
    (tight ..)) control out best
  have inside := local_prefix tail_checked (call.seq sel) site.live tailAt
  let j := t - callClock xs s n k
  have hj : j < callSteps xs s n (k+1) + selectSteps xs s n k := by
    rw [guard_next] at hi
    unfold visitSteps at hi
    unfold j callClock
    unfold callClock at lo
    omega
  have eq : t = callClock xs s n k + j := (Nat.add_sub_of_le lo).symm
  rw [eq, run_add, site.reached, PMF.pure_bind] at mem
  exact site.site.symm.trans_le (inside j hj x mem).2.1

theorem no_second_entry (e : Execution W text writes P entry z (fuel xs s n) T L)
    (tr : PriceTrace P entry z (fuel xs s n) q op)
    (code : At P entry.pc (fragment ctl (lowered text) entry.pc))
    (site : CallAt P entry y a d p xs s n k)
    (sep : Apart d m writes) (hx : ∀ r, Represents (a r) (xs r)) (hs : Represents p s)
    (hk : k < Pick.count n) (lo : callClock xs s n k < t)
    (hi : t < guardClock xs s n (k+1)) : (q t).pc ≠ entry.pc+31 := by
  intro hit
  have bound := (clock_order xs s n hk).2.2.2
  obtain ⟨_, p₁, p₂, _⟩ := approach_site e code tr (by omega) hit
  by_cases first : t = callClock xs s n k + 1
  · have prev : t-1 = callClock xs s n k := by omega
    have eq := ExpLoop.same_state ((tr.path (t-1) (by omega)).symm.trans (prev ▸ site.reached))
    rw [eq, site.site] at p₁
    omega
  · have h := tail_inside site sep hx hs code hk (t := t-2) (by omega) (by omega)
      (tr.support (by omega))
    omega

/-- An arrival is impossible at any of the four clocks starting with a guard. -/
theorem near_guard (e : Execution W text writes P entry z (fuel xs s n) T L)
    (tr : PriceTrace P entry z (fuel xs s n) q op)
    (code : At P entry.pc (fragment ctl (lowered text) entry.pc))
    (ht : t < fuel xs s n) (site : (q t).pc = entry.pc+31)
    (pc : (q (guardClock xs s n k)).pc = entry.pc+25)
    (hi : t < guardClock xs s n k+4) : t < guardClock xs s n k := by
  obtain ⟨_, p₁, p₂, p₃⟩ := approach_site e code tr ht.le site
  by_contra! lo
  have cases : guardClock xs s n k = t ∨ guardClock xs s n k = t-1 ∨
      guardClock xs s n k = t-2 ∨ guardClock xs s n k = t-3 := by omega
  rcases cases with h | h | h | h <;> rw [h] at pc <;> omega

#print axioms tail_inside
#print axioms no_second_entry
#print axioms near_guard

end CVPRelease.PickLoop
