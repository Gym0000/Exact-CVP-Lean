import ExactCVP.ReleaseBucketDrawRun

/-! # Counting physical random instructions

A schedule describes every supported state before every fetch. The times
are relative instruction counts, independent of operand prices.
-/

namespace CVPRelease.BucketDraw

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open TapeRAM

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm.LinkedBounds

def Silent (P : LinftySVP.Algorithm.Program) (s : LinftySVP.Algorithm.State) (d : ℕ) : Prop :=
  ∀ i < d, ∀ y ∈ (run P i s).support, ∀ a, P[y.pc]? ≠ some (.randBit a)

/-- The first draw is at offset f, then one draw per eight transitions. -/
def CoinSchedule (P : LinftySVP.Algorithm.Program) (s : LinftySVP.Algorithm.State) (d f L : ℕ) : Prop :=
  ∀ i < d, ∀ y ∈ (run P i s).support, ∀ a,
    P[y.pc]? = some (.randBit a) ↔ a = 23 ∧ ∃ t < L, i = f + 8*t

def deterministic : LinftySVP.Algorithm.Instr → Bool
  | .randBit _ => false
  | _ => true

variable {w : Window} {P : LinftySVP.Algorithm.Program} {s z : LinftySVP.Algorithm.State}
    {d e f L r target : ℕ} {E : Finset ℕ}

theorem Exact.silent {t : Text} {post : LinftySVP.Algorithm.Memory → Prop}
    (a : Exact w t s.mem d E post) (nonempty : 0 < (lowered t).size)
    (static : (image t s.pc).all deterministic = true)
    (live : s.halted = false) (placed : At P s.pc (image t s.pc)) : Silent P s d := by
  intro i hi y hy reg fetch
  have inside := Pilot.B.draw_local_fetch placed (ticks := d) (by
    intro R atR v hv
    obtain ⟨x, path, _⟩ := a.placed nonempty live atR
    rw [path.span.run] at hv
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hv
    exact path.live) hi hy fetch
  have bad := List.all_eq_true.mp static _ inside
  cases bad

theorem Silent.join (first : run P d s = PMF.pure z) (a : Silent P s d)
    (b : Silent P z e) : Silent P s (d+e) := by
  intro i hi y hy
  by_cases early : i < d
  · exact a i early y hy
  rw [show i = d+(i-d) by omega, LinftySVP.Algorithm.run_add, first, PMF.pure_bind] at hy
  exact b (i-d) (by omega) y hy

theorem Silent.test (jump : P[s.pc]? = some (.jmpPos r target)) : Silent P s 1 := by
  intro i hi y hy a
  obtain rfl := Nat.lt_one_iff.mp hi
  obtain rfl : y = s := (PMF.mem_support_pure_iff ..).mp hy
  simp [jump]

theorem Silent.edge (live : s.halted = false)
    (placed : At P s.pc [.const ctl 1, .jmpPos ctl target]) : Silent P s 2 := by
  have fst : P[s.pc]? = some (.const ctl 1) := by simpa using placed 0 (by simp)
  have snd : P[(constState s ctl 1).pc]? = some (.jmpPos ctl target) := by
    simpa [LinftySVP.Algorithm.constState, FasterSVP.RAM.State.advance] using placed 1 (by simp)
  have init : run P 1 s = PMF.pure (constState s ctl 1) := by
    rw [LinftySVP.Algorithm.run_one, LinftySVP.Algorithm.step_const _ _ _ _ live fst]
  refine Silent.join (d := 1) (e := 1) init ?_ (Silent.test snd)
  intro i hi y hy a
  obtain rfl := Nat.lt_one_iff.mp hi
  obtain rfl : y = s := (PMF.mem_support_pure_iff ..).mp hy
  simp [fst]

theorem Silent.empty (a : Silent P s d) : CoinSchedule P s d f 0 := by
  intro i hi y hy reg
  simp [a i hi y hy reg]

theorem CoinSchedule.prepend (first : run P d s = PMF.pure z)
    (a : Silent P s d) (b : CoinSchedule P z e f L) :
    CoinSchedule P s (d+e) (d+f) L := by
  intro i hi y hy reg
  by_cases early : i < d
  · rw [iff_false_left (a i early y hy reg)]
    rintro ⟨_, t, _, eq⟩
    omega
  rw [show i = d+(i-d) by omega, LinftySVP.Algorithm.run_add, first, PMF.pure_bind] at hy
  rw [b (i-d) (by omega) y hy reg]
  exact and_congr_right fun _ => exists_congr fun _ => and_congr_right fun _ => by omega

theorem CoinSchedule.append {α : Type} {μ : PMF α} {g : α → LinftySVP.Algorithm.State}
    (first : run P d s = μ.map g) (a : CoinSchedule P s d f L)
    (last : ∀ t < L, f+8*t < d) (b : ∀ t, Silent P (g t) e) :
    CoinSchedule P s (d+e) f L := by
  intro i hi y hy reg
  by_cases early : i < d
  · exact a i early y hy reg
  rw [show i = d+(i-d) by omega, LinftySVP.Algorithm.run_add, first, PMF.bind_map] at hy
  obtain ⟨t, _, ht⟩ := (PMF.mem_support_bind_iff ..).mp hy
  rw [iff_false_left (b t (i-d) (by omega) y ht reg)]
  rintro ⟨_, x, hx, eq⟩
  have := last x hx
  omega

theorem CoinSchedule.flip {g : Bool → LinftySVP.Algorithm.State}
    (fetch : P[s.pc]? = some (.randBit 23)) (flips : run P 1 s = LinftySVP.Algorithm.coin.map g)
    (next : ∀ b, CoinSchedule P (g b) e 7 L) : CoinSchedule P s (1+e) 0 (L+1) := by
  intro i hi y hy reg
  by_cases zero : i = 0
  · subst i
    obtain rfl : y = s := (PMF.mem_support_pure_iff ..).mp hy
    rw [fetch]
    constructor
    · intro eq
      exact ⟨(FasterSVP.RAM.Instr.randBit.inj (Option.some.inj eq)).symm, 0, by omega, rfl⟩
    · rintro ⟨rfl, _⟩
      rfl
  rw [show i = 1+(i-1) by omega, LinftySVP.Algorithm.run_add, flips, PMF.bind_map] at hy
  obtain ⟨b, _, hb⟩ := (PMF.mem_support_bind_iff ..).mp hy
  rw [next b (i-1) (by omega) y hb reg]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨t, ht, eq⟩
    exact ⟨t+1, by omega, by omega⟩
  · rintro ⟨t, ht, eq⟩
    exact ⟨t-1, by omega, by omega⟩

#print axioms Exact.silent
#print axioms CoinSchedule.flip

end CVPRelease.BucketDraw

