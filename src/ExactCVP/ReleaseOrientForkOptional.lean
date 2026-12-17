import ExactCVP.ReleaseOrientForkFixture

/-! # Tests starting at the live dense return site

Each test starts at the comparison PC in the relocated image. No claim
about which replies a general dense solver produces is needed here.
-/

namespace CVPRelease.OrientFork

open LinftySVP.Algorithm (Memory Program State run bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment SameOutside Op testState testState_pc transfer
  transfer_pc transfer_mem)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot)
open Spec (Basis Coeff)
open Edge (Fits RowAt TableAt ExactRun rowView)

variable {m n : ℕ}

namespace Test.Optional
open ScoreFold (Row Reply flag)
open ScoreFold.Test (vec row basis target)

noncomputable def req : Request 1 1 :=
  ⟨⟨7,1⟩, basis, target, fun _ => true, xs, ys, 258, 259, 260, 262, 260, 261⟩

def x := row 262 (-5)
def y := row 263 1
def z := row 264 3

def Allowed (a : Reply 1) := a = none ∨ a = some x ∨ a = some y ∨ a = some z
def packet (a b : Reply 1) : Packet 1 := ⟨a, b, 266, 270⟩
def payload (a : Reply 1) : ℤ := (a.map fun u => (u.1 : ℤ)).getD (-17)

noncomputable def replies (s : Memory) (a b : Reply 1) :=
  let u := ((s.update 262 (-5)).update 263 1).update 264 3
  let v := ((u.update 266 (flag a)).update 267 (payload a)).update 268 (flag b)
  (((v.update 269 (payload b)).update 222 266).update 225 270).update 209 (-55)

noncomputable def image (s : Memory) (a b : Reply 1) := load req (data (replies s a b))

theorem raw (s : Memory) (a b : Reply 1) : Raw req (image s a b) := by
  have old := input (replies s a b) (.inl rfl) (.inl rfl)
  have same (i : ℕ) (hi : 258 ≤ i) : image s a b i = entry xs ys (replies s a b) i := by
    rw [image, entry, outside _ _ _ (by omega), outside _ _ _ (by omega)]
  exact ⟨by decide, (by constructor <;> constructor <;> decide), regs ..,
    fun i j => (same _ (by change 258 ≤ 258 + _ + _; omega)).trans (old.left i j),
    fun i j => (same _ (by change 258 ≤ 259 + _ + _; omega)).trans (old.right i j),
    fun j => (same _ (by change 258 ≤ 260 + _; omega)).trans (old.shift j),
    fun i j => (same _ (by change 258 ≤ 260 + _ + _; omega)).trans (old.matrix i j),
    fun i => (same _ (by change 258 ≤ 261 + _; omega)).trans (old.target i)⟩

noncomputable abbrev win := req.foldWindow 3 270
noncomputable abbrev width := req.foldWidth 3

theorem stored (s : Memory) (a b : Reply 1) {c : Reply 1} (ok : Allowed c)
    (u : Row 1) (e : c = some u) :
    ScoreFold.Located win (image s a b) u ∧ Fits width u.2 := by
  have small : 3 ≤ width := le_max_right ..
  rcases ok with rfl | rfl | rfl | rfl
  · contradiction
  all_goals
    cases e
    refine ⟨⟨by decide, by change _ ≤ 270+1; decide, ?_⟩, fun _ => le_trans ?_ small⟩
    · intro i
      fin_cases i
      rw [image, outside _ _ _ (by decide)]
      simp [data, replies, x, y, z, row, vec, Finsupp.update_apply]
    · simp only [x, y, z, row, vec]
      decide

theorem ready {s : Memory} (clean : Guest.Clean 270 s) {a b : Reply 1}
    (left : Allowed a) (right : Allowed b) : Delivered req 3 (packet a b) (image s a b) := by
  have same (i : ℕ) (hi : 270 ≤ i) : image s a b i = 0 := by
    rw [image, outside _ _ _ (by omega)]
    simp (disch := omega) only [data, replies, Finsupp.update_apply, ite_eq_right, clean i hi]
  refine ⟨by change 262 ≤ 270; decide, ?_, ?_, same, by change 258 ≤ 266; decide, by change 266+4 ≤ 271; decide,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, trivial⟩
  · rw [image, outside _ _ _ (by decide)]
    simp [data, replies, packet, Finsupp.update_apply]
  · rw [image, outside _ _ _ (by decide)]
    simp [data, replies, packet, Finsupp.update_apply]
  · change image s a b 266 = flag a
    rw [image, outside _ _ _ (by decide)]
    simp [data, replies, Finsupp.update_apply]
  · intro u e
    refine ⟨?_, stored s a b left u e⟩
    change a = some u at e
    subst a
    change image s (some u) b 267 = _
    rw [image, outside _ _ _ (by decide)]
    simp [data, replies, payload, Finsupp.update_apply]
  · change image s a b 268 = flag b
    rw [image, outside _ _ _ (by decide)]
    simp [data, replies, Finsupp.update_apply]
  · intro u e
    refine ⟨?_, stored s a b right u e⟩
    change b = some u at e
    subst b
    change image s a (some u) 269 = _
    rw [image, outside _ _ _ (by decide)]
    simp [data, replies, payload, Finsupp.update_apply]

noncomputable def state (s : Memory) (a b : Reply 1) : State :=
  ⟨31, image s a b, false, 81, 0⟩

def Case (s : Memory) (a b : Reply 1) (ticks : ℕ) (tag addr coord : ℤ) : Prop :=
  ∃ u, run (host coin) ticks (state s a b) = PMF.pure u ∧
    u.pc = 305 ∧ u.halted = false ∧ u.mem 216 = tag ∧ u.mem 217 = addr ∧
    u.mem 225 = 271 ∧ read 1 u.mem = vec coord ∧ Guest.Clean 271 u.mem ∧
    u.time ≤ 81 + req.foldCost 3 270 305 ∧ WritePrefix (host coin) (state s a b) ticks low

theorem check {s : Memory} (clean : Guest.Clean 270 s) {a b : Reply 1}
    (left : Allowed a) (right : Allowed b) :
    ∃ u, Returned req coin 1 3 305 (packet a b) (host coin) (state s a b) u :=
  return_placed (s := state s a b) (raw s a b) (ready clean left right) rfl rfl
    (placement (here coin)) le_rfl

theorem check_case {s : Memory} {a b : Reply 1} {u : State}
    (ret : Returned req coin 1 3 305 (packet a b) (host coin) (state s a b) u)
    {tag addr coord : ℤ} (out : u.mem 216 = tag ∧ u.mem 217 = addr ∧ read 1 u.mem = vec coord) :
    Case s a b ((packet a b).ticks 1+2) tag addr coord := by
  have tail := ret.out.result.pointer
  have clean : Guest.Clean 271 u.mem := by
    obtain ⟨_, H, _, top, _, _, _, _, h⟩ := tail
    have eq : H = 271 := Int.ofNat_inj.mp (top.symm.trans ret.out.tail)
    exact eq ▸ h
  exact ⟨u, ret.paid.span.run, ret.next, ret.paid.live, out.1, out.2.1,
    ret.out.tail, out.2.2, clean, (ret.charged (H := 270) le_rfl).time, ret.paid.written⟩

/-- Two absences, both single-hit orders, a tie between distinct rows,
and a strict improvement. These counts include the compiler's transfer. -/
theorem outcomes {s : Memory} (clean : Guest.Clean 270 s) :
    Case s none none 36 0 270 0 ∧
    Case s (some z) none 71 1 264 3 ∧
    Case s none (some z) 71 1 264 3 ∧
    Case s (some x) (some y) 108 1 262 (-5) ∧
    Case s (some z) (some x) 108 1 262 (-5) := by
  have no : Allowed none := .inl rfl
  have hx : Allowed (some x) := .inr (.inl rfl)
  have hy : Allowed (some y) := .inr (.inr (.inl rfl))
  have hz : Allowed (some z) := .inr (.inr (.inr rfl))
  obtain ⟨_, a⟩ := check clean no no
  obtain ⟨_, b⟩ := check clean hz no
  obtain ⟨_, c⟩ := check clean no hz
  obtain ⟨_, d⟩ := check clean hx hy
  obtain ⟨_, e⟩ := check clean hz hx
  obtain ⟨flag, ptr, zero, _⟩ := a.out.both_missing rfl rfl
  refine ⟨check_case a ⟨flag, ptr, zero⟩, check_case b (b.out.only_first (x := z) rfl rfl),
    check_case c (c.out.only_second (y := z) rfl rfl), check_case d ?_, check_case e ?_⟩
  · obtain ⟨tag, val⟩ := d.out.both_present (x := x) (y := y) rfl rfl
    have tie : Tiny.score req.B req.t y.2 = Tiny.score req.B req.t x.2 := ScoreFold.Test.tie
    rw [Tiny.score_eq, Tiny.score_eq] at tie
    rw [tie, ite_eq_right (lt_irrefl _)] at val
    exact ⟨tag, val⟩
  · obtain ⟨tag, val⟩ := e.out.both_present (x := z) (y := x) rfl rfl
    have lt : Tiny.score req.B req.t x.2 < Tiny.score req.B req.t z.2 := ScoreFold.Test.improve
    rw [Tiny.score_eq, Tiny.score_eq] at lt
    rw [ite_eq_left lt] at val
    exact ⟨tag, val⟩

#print axioms ready
#print axioms outcomes
end Test.Optional

end CVPRelease.OrientFork

