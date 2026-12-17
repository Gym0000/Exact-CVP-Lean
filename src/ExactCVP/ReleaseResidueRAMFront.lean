import ExactCVP.ReleaseResidueRAMRound

/-! Locate the first digit test and exclude earlier stores in the physical image. -/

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

def front : Text := .seq prepare (.seq attempt (block digitInit))

def startTicks (p : ℕ) (x : Tape n H) :=
  26 + 5*n + 16*width n p + branchTicks (Nat.pow p n) (raw p x)

theorem split_clock (p : ℕ) (x : Tape n H) : ticks p x = startTicks p x + 8*n + 3 := by
  unfold ticks startTicks
  omega

theorem split_code (pc : ℕ) :
    fragment ctl (lowered residueText) pc =
      fragment ctl (lowered front) pc ++ fragment ctl (lowered digitLoop) (pc+49) := rfl

theorem front_path (hp : 0 < p) (small : p < 2 ^ (H+17))
    (b : Bounds w n H src dst) (e : Entry m p src dst x) :
    ∃ u, Ticket.Path w scratch front m u (startTicks p x) (reads src p x) ∧
      Cursor u p dst n (accepted p x) := by
  obtain ⟨y, f, d⟩ := prepare_path hp small b e
  have ey := e.scratch b.toLayout f.frame
  obtain ⟨v, g, sel⟩ := attempt_path hp small b ey d
  have ev := ey.scratch b.toLayout g.frame
  have fit := (Nat.size_le_size (accepted_lt hp x).le).trans (b.power hp small le_rfl)
  obtain ⟨u, k, out⟩ := digit_init_path b ev sel fit
  have path := f.seq (g.seq (Lookup.widenPath k draw_sub))
  rw [List.append_nil, List.nil_append] at path
  have eq : startTicks p x = 15+5*n+7*width n p +
      (9*width n p+8+branchTicks (p^n) (raw p x)+3) := by
    change 26+5*n+16*width n p+branchTicks (p^n) (raw p x) = _
    omega
  rw [eq]
  exact ⟨u, path, out⟩

private theorem front_clear (base : ℕ) :
    (fragment ctl (lowered front) base).all
      (fun op => match op with | .store .. => false | _ => true) = true := rfl

namespace Execution

variable (f : Execution w P s z p src dst x)
    (tr : Trace P s z (ticks p x) w.hi (dataWidth w) q ops)
include f

theorem loop_code :
    At P (s.pc+49) (fragment ctl (lowered digitLoop) (s.pc+49)) := by
  have h := f.atPC
  rw [split_code] at h
  exact h.right

include tr in
theorem first_test :
    (q (startTicks p x)).pc = s.pc+49 ∧
    Cursor (q (startTicks p x)).mem p dst n (accepted p x) ∧
    ∀ j < startTicks p x, ops j ≠ .store 21 24 := by
  have code := f.atPC
  rw [split_code] at code
  obtain ⟨u, path, cur⟩ := front_path f.pos f.small f.bounds f.entry
  obtain ⟨v, mem, pc, live, span⟩ := path.steps s rfl
  have ret := (span P f.start code.left _ le_rfl).run
  have fit : startTicks p x ≤ ticks p x := by rw [split_clock]; omega
  have eq := ExpLoop.same_state ((tr.path _ fit).symm.trans ret)
  refine ⟨by rw [eq]; exact pc, by rw [eq, mem]; exact cur, ?_⟩
  intro j hj h
  have fetch := tr.fetch j (hj.trans_le fit)
  rw [h] at fetch
  have inside := Pilot.B.draw_local_fetch code.left (ticks := startTicks p x)
    (fun Q atQ y hy => by
      rw [(span Q f.start atQ _ le_rfl).run] at hy
      obtain rfl : y = v := (PMF.mem_support_pure_iff _ _).mp hy
      exact live f.start) hj (tr.toPriceTrace.support (hj.le.trans fit)) fetch
  have bad := List.all_eq_true.mp (front_clear s.pc) _ inside
  cases bad

end Execution

#print axioms front
#print axioms startTicks
#print axioms Execution.first_test

end CVPRelease.ResidueRAM
