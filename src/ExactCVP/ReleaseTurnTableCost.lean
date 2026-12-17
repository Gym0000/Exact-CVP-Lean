import ExactCVP.ReleaseTurnTableRun

/-! # Logarithmic price including relocated control transfers -/

namespace CVPRelease.TurnTable

open LinftySVP.Algorithm (Memory addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun)

variable {u : Memory} {X c Y h N f : ℕ}

variable {P : Program} {x z : State}
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

/-- The sum counts each raw port once, including the two pointer bases. -/
def inputBits (X c Y h N f : ℕ) :=
  DenomRAM.addrLen X + DenomRAM.addrLen c + DenomRAM.addrLen Y + DenomRAM.addrLen h +
    DenomRAM.addrLen N + DenomRAM.addrLen f

def timeBudget (T b p : ℕ) :=
  let d := b+p+10
  (1+3*d+(d+3)*(d+3))*(20*(T+1))

theorem sum_size (a b : ℕ) : (a+b).size ≤ max a.size b.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have ha := Nat.size_le.mp (le_max_left a.size b.size)
  have hb := Nat.size_le.mp (le_max_right a.size b.size)
  omega

theorem prod_size (a b : ℕ) : (a*b).size ≤ a.size+b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp le_rfl) (Nat.size_le.mp le_rfl)

theorem window_bits (X c Y h N f : ℕ) :
    (window X c Y h N f).hi.size ≤ inputBits X c Y h N f + 8 := by
  have t : (count c h N).size ≤ c.size+h.size+N.size+3 := by
    unfold count
    have := sum_size c 1
    have := sum_size (c+1) (c*h*N)
    have := prod_size c h
    have := prod_size (c*h) N
    rw [Nat.size_one] at *
    omega
  let A := X+2*c
  let B := Y+2*h
  let C := f+3*count c h N
  have la : A.size ≤ X.size+c.size+3 := by
    unfold A
    have q := prod_size 2 c
    rw [show (2:ℕ).size = 2 by decide] at q
    have := sum_size X (2*c)
    omega
  have lb : B.size ≤ Y.size+h.size+3 := by
    unfold B
    have q := prod_size 2 h
    rw [show (2:ℕ).size = 2 by decide] at q
    have := sum_size Y (2*h)
    omega
  have lc : C.size ≤ f.size+c.size+h.size+N.size+6 := by
    unfold C
    have q := prod_size 3 (count c h N)
    rw [show (3:ℕ).size = 2 by decide] at q
    have := sum_size f (3*count c h N)
    omega
  change (A+B+N+c*h+C).size ≤ _
  have := prod_size c h
  have := sum_size A B
  have := sum_size (A+B) N
  have := sum_size (A+B+N) (c*h)
  have := sum_size (A+B+N+c*h) C
  simp only [inputBits, DenomRAM.addrLen_eq]
  change _ ≤ X.size+c.size+Y.size+h.size+N.size+f.size+8
  omega

theorem price_bound (X c Y h N f pc : ℕ) :
    (window X c Y h N f).unit (pc+57)*ticks c h N ≤
      timeBudget (count c h N) (inputBits X c Y h N f) pc.size := by
  let W := window X c Y h N f
  have pcBound : (pc+57).size ≤ pc.size+7 := by
    have q := sum_size pc 57
    rw [show (57:ℕ).size = 6 by decide] at q
    omega
  have high : W.hi.size ≤ inputBits X c Y h N f + 8 := window_bits ..
  have atMost : DenomRAM.addrLen (max W.hi (pc+57)) ≤ inputBits X c Y h N f + pc.size+10 := by
    rw [DenomRAM.addrLen_eq]
    change (max W.hi (pc+57)).size ≤ _
    rcases le_total W.hi (pc+57) with le|le
    · rw [max_eq_right le]; omega
    · rw [max_eq_left le]; omega
  rw [GridRAM.charge_eq]
  change GridRAM.charge W.hi (pc+57) 0 (ticks c h N) ≤ _
  simp only [GridRAM.charge, timeBudget, zero_add]
  have bound := ticks_le c h N
  gcongr

theorem regular : GridRAM.Regular text := ⟨fun _ => rfl, rfl⟩

theorem embedded (pre post : Program) :
    At (pre ++ code pre.length ++ post) pre.length (code pre.length) := by
  intro i hi
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- A return in a live context, with arbitrary continuation and charged PC. -/
structure Placed (P : Program) (x z : State) (X c Y h N f : ℕ) : Prop where
  path : ExactRun (window X c Y h N f) text x.mem z.mem (ticks c h N) (writes f (count c h N))
  out : Result X c Y h N f z.mem
  pc : z.pc = x.pc+57
  live : z.halted = false
  span : ∀ L, x.pc+57 ≤ L → Span (window X c Y h N f) L P x z (ticks c h N)
  frame : WritePrefix P x (ticks c h N) (writes f (count c h N))

theorem place (path : ExactRun (window X c Y h N f) text x.mem u (ticks c h N)
    (writes f (count c h N))) (out : Result X c Y h N f u)
    (live : x.halted = false) (here : At P x.pc (code x.pc)) :
    ∃ z, z.mem = u ∧ Placed P x z X c Y h N f := by
  obtain ⟨z, mem, pc, alive, spans⟩ := path.steps x rfl
  have span := spans P live here
  rw [text_size] at pc span
  exact ⟨z, mem, mem.symm ▸ path, mem.symm ▸ out, pc, alive live, span,
    path.writes P x rfl live here⟩

namespace Placed

variable (p : Placed P x z X c Y h N f)
include p

theorem law : run P (ticks c h N) x = PMF.pure z := (p.span _ le_rfl).run

theorem resume (fuel : ℕ) : run P (ticks c h N+fuel) x = run P fuel z := by
  rw [run_add, p.law, PMF.pure_bind]

theorem time : z.time ≤ x.time + timeBudget (count c h N) (inputBits X c Y h N f) x.pc.size :=
  (p.span _ le_rfl).time.trans (Nat.add_le_add_left (price_bound ..) _)

theorem prefix_at {j : ℕ} {v : State} (hf : 258 ≤ f)
    (le : j ≤ ticks c h N) (hv : v ∈ (run P j x).support) :
    v.halted = false ∧ SameOutside (writes f (count c h N)) x.mem v.mem ∧
    Preserved f (count c h N) x.mem v.mem ∧
    v.time ≤ x.time + timeBudget (count c h N) (inputBits X c Y h N f) x.pc.size := by
  have fr := p.frame.frame j le v hv
  refine ⟨GridRAM.live_prefix p.law p.live le hv, fr, preserved hf fr, ?_⟩
  obtain ⟨w,hw⟩ := (run P (ticks c h N-j) v).support_nonempty
  have mem : w ∈ (run P (ticks c h N) x).support := by
    rw [← Nat.add_sub_of_le le, run_add]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨v,hv,hw⟩
  rw [p.law, PMF.mem_support_pure_iff] at mem
  subst w
  exact (FasterSVP.RAM.run_time_mono _ _ _ _ hw).trans p.time

end Placed

#print axioms inputBits
#print axioms timeBudget
#print axioms price_bound
#print axioms place
#print axioms Placed.prefix_at

end CVPRelease.TurnTable
