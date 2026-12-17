import ExactCVP.ReleaseAttemptTrace

/-!
# Subintervals of the placed execution

The Gaussian text starts after exactly fifteen executed instructions.
The invalid path instead executes just the first five instructions of
the image and jumps to the return address.
-/

namespace CVPRelease.Attempt

open LinftySVP.Algorithm hiding h
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SamplingABI
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open ScalarBounds (ratBits)
open ExpLoop (Return)

variable {W : Window} {P : Program} {s z : State} {q c : ℚ} {w p i u L : ℕ}

private theorem enter_valid (room : ctl < W.hi) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered text) s.pc))
    (limit : s.pc+135 ≤ L) (a : Header s.mem q c p) (r : Words s.mem i u)
    (g : GateBits q c p i (W.env 0).width) (valid : i < count q c p) :
    ∃ v : State, Span W L P s v 2 ∧ v.pc = s.pc+5 ∧ v.halted = false ∧
      SameOutside writes s.mem v.mem ∧ At P v.pc (fragment ctl (lowered validText) v.pc) := by
  obtain ⟨x, first⟩ := (gate_exact room a r g).placed live code.first
    (by change s.pc + 1 ≤ L; omega)
  have pc : x.pc = s.pc+1 := first.pc
  have placed : At P x.pc (fragment ctl
      (.ifPos 20 (lowered validText) (lowered rejectText)) x.pc) := by
    rw [pc]
    exact code.second
  rw [fragment_ifPos] at placed
  have head : P[x.pc]? = some (.jmpPos 20 (x.pc+4)) := placed.left.left.left 0 (by simp)
  have on : 0 < x.mem 20 := by rw [first.value]; omega
  have word : bits (x.mem 20) ≤ (W.env 0).width := by rw [first.value]; exact g.guard
  have branch := Steps.testSpan (w := W) (L := L) first.live head (by omega)
    (show 20 < W.hi from Nat.lt_trans (by decide : 20 < 256) room) word
  let v := testState 20 (x.pc+4) x
  have next : v.pc = x.pc+4 := by rw [testState_pc, ite_eq_left on]
  refine ⟨v, first.span.join branch, next.trans (by omega), rfl, first.frame.mono invalid_subset, ?_⟩
  rw [next]
  exact placed.right

/-- A valid execution split at both ends of the actual call. All three
spans use the original program, limit and clock. The last state is the
one supplied by the full path, including its status and time. -/
theorem call_in_run (room : ctl < W.hi) (wide : width (w+p) ≤ (W.env 0).width)
    (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered text) s.pc))
    (limit : s.pc+135 ≤ L) (a : Header s.mem q c p) (r : Words s.mem i u) (hq : 0 < q) (hp : 1 ≤ p)
    (hw : ratBits q ≤ w) (hc : ratBits c ≤ w) (hi : i < 2^indexSize q c p) (hu : u < 2^h p)
    (valid : i < count q c p) (path : run P (steps q c p i u) s = PMF.pure z) :
    let k := candidate q c p i
    ∃ x y : State, Span W L P s x 15 ∧ x.pc = s.pc+18 ∧ x.halted = false ∧
      Ready q c p k x.mem ∧ At P x.pc (fragment ctl (lowered GaussRAM.text) x.pc) ∧
      Return W L P x y GaussRAM.text (callSteps q c p k) GaussRAM.writes (Evaluated q c p k) ∧
      y.pc = s.pc+129 ∧
      Return W L P y z finishText (finishSteps (IntegerSampler.ticket q c (h p) k) u)
        finishWrites (Decided q c p u k) := by
  intro k
  have cert := ScalarBounds.shifted_bounds hq hw hc hp
  have g := gate_bits hq cert hi wide
  have bnd := candidate_bounds hq cert valid
  obtain ⟨v, gate, pc, running, fr, site⟩ := enter_valid room live code limit a r g valid
  obtain ⟨x, setup⟩ := (prepare_exact room wide (header_frame a fr) (words_frame r fr)
    hp hw hc g bnd).placed running site.first (by change v.pc + 13 ≤ L; omega)
  have pcx : x.pc = s.pc+18 := by rw [setup.pc, pc]; rfl
  have call : At P x.pc (fragment ctl (lowered GaussRAM.text) x.pc) := by
    rw [pcx]
    exact call_placed code
  obtain ⟨y, inner⟩ := (call_exact room wide hq hp bnd setup.value).placed (L := L) setup.live call
    (by rw [GaussRAM.text_size]; omega)
  have pcy : y.pc = s.pc+129 := by rw [inner.pc, pcx, GaussRAM.text_size]
  have finish : At P y.pc (fragment ctl (lowered finishText) y.pc) := by
    rw [inner.pc, setup.pc]
    exact site.second.second
  have small := (small_le _).trans wide
  have prec := precision_le hp
  have saved := words_frame r ((fr.trans setup.frame).trans (inner.frame.mono gauss_subset))
  obtain ⟨z', last⟩ := (decide_exact room (by omega : h p+2 ≤ (W.env 0).width)
    saved hq hu inner.value).placed inner.live finish (by change y.pc + 6 ≤ L; omega)
  have all := gate.join (setup.span.join (inner.span.join last.span))
  have joined : run P (steps q c p i u) s = PMF.pure z' := by
    rw [steps, ite_eq_left valid, ← Nat.add_assoc]
    exact all.run
  have same := ExpLoop.same_state (path.symm.trans joined)
  subst z'
  exact ⟨x, y, gate.join setup.span, pcx, setup.live, setup.value, call, inner, pcy, last⟩

/-- These are all the fetches on the invalid path. In particular no
proposal, row, or coin data are accessed, including at index equality. -/
theorem invalid_fetches {states : ℕ → State} {ops : ℕ → Instr}
    (code : At P s.pc (fragment ctl (lowered text) s.pc))
    (a : Header s.mem q c p) (r : Words s.mem i u) (bad : count q c p ≤ i)
    (tr : GaussRAM.PriceTrace P s z 5 states ops) :
    ops 0 = .sub 20 232 240 ∧ ops 1 = .jmpPos 20 (s.pc+5) ∧
    ops 2 = .const 242 0 ∧ ops 3 = .const 256 1 ∧ ops 4 = .jmpPos 256 (s.pc+135) := by
  rw [text_image] at code
  have front := code.left
  have instr (j : ℕ) (hj : j < 5) (pc : (states j).pc = s.pc+j) :
      some (ops j) = _ := (tr.fetch j hj).symm.trans
        (pc.symm ▸ front j (show j < 18 by omega))
  have op0 : ops 0 = .sub 20 232 240 :=
    Option.some.inj (instr 0 (by decide) (by rw [tr.start, Nat.add_zero]))
  have pc1 : (states 1).pc = s.pc+1 := by
    rw [tr.next 0 (by decide), op0, tr.start]
    rfl
  have op1 : ops 1 = .jmpPos 20 (s.pc+5) := Option.some.inj (instr 1 (by decide) pc1)
  have nonpos : ¬ 0 < (states 1).mem 20 := by
    rw [tr.next 0 (by decide), op0, tr.start]
    change ¬ 0 < (s.mem.update 20 (s.mem 232 - s.mem 240)) 20
    rw [Finsupp.update_apply, ite_eq_left rfl, a.cells, r.index]
    omega
  have pc2 : (states 2).pc = s.pc+2 := by
    rw [tr.next 1 (by decide), op1]
    change (testState 20 (s.pc+5) (states 1)).pc = _
    rw [testState_pc, ite_eq_right nonpos, pc1]
  have op2 : ops 2 = .const 242 0 := Option.some.inj (instr 2 (by decide) pc2)
  have pc3 : (states 3).pc = s.pc+3 := by
    rw [tr.next 2 (by decide), op2]
    exact congrArg Nat.succ pc2
  have op3 : ops 3 = .const 256 1 := Option.some.inj (instr 3 (by decide) pc3)
  have pc4 : (states 4).pc = s.pc+4 := by
    rw [tr.next 3 (by decide), op3]
    exact congrArg Nat.succ pc3
  exact ⟨op0, op1, op2, op3, Option.some.inj (instr 4 (by decide) pc4)⟩

end CVPRelease.Attempt
