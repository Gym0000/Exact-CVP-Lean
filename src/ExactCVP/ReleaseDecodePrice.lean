import ExactCVP.ReleaseDecodeCode

/-!
# Placement and the price of jumps

The generic structured window includes the code address in its bound on
every operand. For this fixed image, relocation changes only jump targets.
Replaying the actual path at the installed PC lets us charge the extra
address bits linearly, even in an arbitrarily long host.
-/

namespace CVPRelease.Decode

open LinftySVP.Algorithm (Program Instr State Memory addressBits instructionCost deterministicState
  run run_one run_add step step_deterministic init)
open LinftySVP.Algorithm.Structured (At)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit

variable {s t u v : State} {P Q : Program} {b j F cap n : ℕ}

/-- Relocation of absolute jump targets inside a returning fragment. -/
def relocate (b : ℕ) : Instr → Instr
  | .jmpPos a p => .jmpPos a (b+p)
  | i => i

theorem image_relocate (b : ℕ) : image b = (image 0).map (relocate b) := rfl

theorem image_deterministic (b : ℕ) : (image b).all Pilot.Relay.oldClean = true := rfl

private theorem moved (i : Instr) (base : v.pc = b + s.pc) (same : v.mem = s.mem) :
    let x := deterministicState s i
    let y := deterministicState v (relocate b i)
    y.pc = b + x.pc ∧ y.mem = x.mem ∧
    y.time + s.time ≤ v.time + x.time + (addressBits b + 1) := by
  change ((relocate b i).exec v.pc v.mem).1 = b + (i.exec s.pc s.mem).1 ∧
    ((relocate b i).exec v.pc v.mem).2 = (i.exec s.pc s.mem).2 ∧
    v.time + instructionCost v.mem (relocate b i) + s.time ≤
      v.time + (s.time + instructionCost s.mem i) + (addressBits b + 1)
  rw [base, same]
  cases i with
  | jmpPos a p =>
    have extra := Clear.bits_add_le b p
    unfold addressBits at extra ⊢
    simp only [relocate, FasterSVP.RAM.Instr.exec, instructionCost, FasterSVP.RAM.Instr.cost]
    split <;> exact ⟨by omega, trivial, by omega⟩
  | _ =>
    simp only [relocate, FasterSVP.RAM.Instr.exec, Nat.add_assoc, true_and]
    omega

/-- A live path in the reference image never needs a caller instruction.
The comparison is between two executions with their own accumulated clocks. -/
private theorem replay (cleanQ : Q.all Pilot.Relay.oldClean = true)
    (pl : At P b (Q.map (relocate b))) (path : t ∈ (run Q j s).support)
    (ends : t.halted = false) (live : v.halted = false)
    (base : v.pc = b + s.pc) (same : v.mem = s.mem) :
    ∃ u ∈ (run P j v).support,
      u.time + s.time ≤ v.time + t.time + (addressBits b + 1) * j := by
  induction j generalizing s v with
  | zero =>
    obtain rfl : t = s := (PMF.mem_support_pure_iff ..).mp path
    exact ⟨v, (PMF.mem_support_pure_iff ..).mpr rfl, by simp⟩
  | succ j ih =>
    have sl := Export.live_before path ends
    obtain ⟨x, first, tail⟩ := (PMF.mem_support_bind_iff ..).mp path
    have xl := Export.live_before tail ends
    change x ∈ (step Q s).support at first
    cases fetch : Q[s.pc]? with
    | none =>
      simp [FasterSVP.RAM.step, sl, fetch] at first
      subst x
      contradiction
    | some i =>
      have good := List.all_eq_true.mp cleanQ i (List.mem_of_getElem? fetch)
      have det : ∀ a, i ≠ .randBit a := by rintro a rfl; contradiction
      have nh : i ≠ .halt := by
        rintro rfl
        rw [LinftySVP.Algorithm.step_halt _ _ sl fetch, PMF.mem_support_pure_iff] at first
        subst x
        contradiction
      have high : P[v.pc]? = some (relocate b i) := by
        have lt : s.pc < Q.length := List.getElem?_eq_some_iff.mp fetch |>.choose
        rw [base, pl _ (by simpa using lt), List.getElem?_map, fetch]
        rfl
      have stepHigh := step_deterministic P v (relocate b i) live high
        (by cases i <;> simp_all [relocate]) (by cases i <;> simp_all [relocate])
      rw [step_deterministic Q s i sl fetch nh det, PMF.mem_support_pure_iff] at first
      subst x
      obtain ⟨pos, eq, pay⟩ := moved i base same
      obtain ⟨u, hu, cost⟩ := ih tail (v := deterministicState v (relocate b i)) rfl pos eq
      refine ⟨u, (PMF.mem_support_bind_iff ..).mpr ⟨_, ?_, hu⟩, ?_⟩
      · change _ ∈ (step P v).support
        rw [stepHigh, PMF.mem_support_pure_iff]
      · rw [Nat.mul_succ]
        omega

/-- Widening changes neither the clock nor the execution length. -/
theorem widen {w w' : Window} {a : Text} {m m' : Memory}
    (h : Steps w a m m' j) (hi : w.hi ≤ w'.hi) (width : w.width ≤ w'.width) :
    Steps w' a m m' j := by
  intro s mem
  obtain ⟨t, out, pc, live, exec⟩ := h s mem
  refine ⟨t, out, pc, live, ?_⟩
  intro P runS place L fit
  have old := exec P runS place L fit
  have bits : addressBits (max w.hi L) ≤ addressBits (max w'.hi L) :=
    Nat.size_le_size (max_le_max hi le_rfl)
  have wider : (w.env L).width ≤ (w'.env L).width :=
    Nat.add_le_add_right (Nat.add_le_add width bits) _
  have unit : w.unit L ≤ w'.unit L := by
    unfold Window.unit LinftySVP.Layered.price
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ bits) _)
      (Nat.pow_le_pow_left (Nat.add_le_add_right wider _) _)
  exact ⟨old.run, old.prefix.mono hi wider,
    old.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ unit) _)⟩

def window (F cap : ℕ) : Window := Parse.window F (cap + (4 * addressBits F + 3))

def fuel (cap : ℕ) := 22 * cap + 18

/-- Polynomial surcharge, with no solver fuel or placement parameter. -/
def overhead (F cap : ℕ) :=
  (1 + 3 * addressBits F + (cap + 5 * addressBits F + 6)^2 + 7) * fuel cap

theorem rank_width (hc : cap ≤ F) (hn : n ≤ F) :
    (Parse.rankWindow cap n).width ≤ (window F cap).width := by
  have a := Nat.size_le_size hc
  have b := Nat.size_le_size hn
  change 2 * (cap.size + n.size + 1) + 1 ≤ cap + (4 * F.size + 3)
  omega

theorem charge (lo : 257 ≤ F) (pc : s.pc = b + 22)
    (pl : At P s.pc (image s.pc)) (live : s.halted = false)
    (path : Steps (window F cap) text s.mem t.mem j)
    (law : run P j s = PMF.pure t) (duration : j ≤ fuel cap) :
    t.time ≤ s.time + overhead F cap + addressBits b * fuel cap := by
  obtain ⟨v, _, _, endLive, exec⟩ := path (init s.mem) rfl
  have low := exec (image 0) rfl (At.self _) 45 (by exact le_rfl)
  have mem : v ∈ (run (image 0) j (init s.mem)).support := by rw [low.run]; simp
  rw [image_relocate] at pl
  obtain ⟨u, hu, toll⟩ := replay (image_deterministic 0) pl mem (endLive rfl) live rfl rfl
  rw [law, PMF.mem_support_pure_iff] at hu
  subst u
  have time : v.time ≤ 0 + (window F cap).unit 45 * j := low.time
  have unit : (window F cap).unit 45 =
      1 + 3 * addressBits F + (cap + 5 * addressBits F + 6)^2 := by
    change 1 + 3 * addressBits (max F 45) +
      (cap + (4 * addressBits F + 3) + addressBits (max F 45) + 2 + 1)^2 = _
    rw [max_eq_left (by omega), show cap + (4 * addressBits F + 3) + addressBits F + 2 + 1 =
      cap + 5 * addressBits F + 6 by omega]
  have jump : addressBits s.pc ≤ addressBits b + 5 + 1 := pc ▸ Clear.bits_add_le b 22
  have bound := Nat.mul_le_mul (show addressBits s.pc + 1 ≤ addressBits b + 7 by omega) duration
  have upper := time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ duration) _)
  rw [unit] at upper
  rw [Nat.add_mul (addressBits b) 7] at bound
  rw [overhead, Nat.add_mul]
  omega

#print axioms image_relocate
#print axioms widen
#print axioms charge

end CVPRelease.Decode
