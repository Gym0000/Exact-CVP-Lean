import ExactCVP.ReleaseTinyScanResult

/-! # Exact return and logarithmic cost in arbitrary caller code -/

namespace CVPRelease.TinyScan

open LinftySVP.Algorithm (Memory bits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table Vec digits solve)
open Tiny (leafCount)
open ScoreRAM (Traced)
open Edge (RowAt TableAt ExactRun Observed Log)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)

variable {W : Window} {p : Ports} {n w a j L : ℕ} {C : Table n} {b : Vec n}
  {P : Program} {s z : State}

/-- This witness uses one state for the compositional and placed executions. -/
structure Execution (W : Window) (L : ℕ) (p : Ports) (w : ℕ) (C : Table n) (b : Vec n)
    (P : Program) (s z : State) : Prop where
  out : Output p w C b z.mem
  next : z.pc = s.pc + 102
  live : z.halted = false
  path : Traced W text s.mem z.mem (ticks n) (writes p n) (accessLog p C b)
  span : Span W L P s z (ticks n)
  stores : WritePrefix P s (ticks n) (writes p n)
  accesses : Chunks.Follows P s (accessLog p C b)

theorem placed (l : Layout W p n) (h : Input p C b s.mem) (fit : Fits w C b)
    (wide : width n w ≤ (W.env 0).width) (live : s.halted = false) :
    ∃ z, ∀ P, At P s.pc (program s.pc) → ∀ L, s.pc + 102 ≤ L →
      Execution W L p w C b P s z := by
  obtain ⟨u, path, out⟩ := exact_run l h fit wide
  obtain ⟨z, mem, pc, running, act⟩ := path.steps s rfl
  subst u
  exact ⟨z, fun P code L lim =>
    ⟨out, pc, running live, path, act P live code L lim,
      path.writes P s rfl live code, path.accesses P s rfl live code⟩⟩

theorem Execution.runs (e : Execution W L p w C b P s z) :
    Runs W text s.mem (ticks n) (writes p n) (fun u => u = z.mem ∧ Output p w C b u) :=
  e.path.runs ⟨rfl, e.out⟩

theorem Execution.frame (e : Execution W L p w C b P s z) (j : ℕ) (hj : j ≤ ticks n)
    (v : State) (hv : v ∈ (run P j s).support) : SameOutside (writes p n) s.mem v.mem :=
  e.stores.frame j hj v hv

theorem Execution.resume (e : Execution W L p w C b P s z) (k : ℕ) :
    run P (ticks n + k) s = run P k z := by
  rw [LinftySVP.Algorithm.run_add, e.span.run, PMF.pure_bind]

def machineWindow (p : Ports) (n w : ℕ) : Window := ⟨258, stop p n, width n w, by decide⟩

theorem concrete (l : Separate p n) (w : ℕ) : Layout (machineWindow p n w) p n := ⟨l, le_rfl⟩

theorem wide_enough (p : Ports) (n w : ℕ) :
    width n w ≤ ((machineWindow p n w).env 0).width := by
  simp only [machineWindow, Window.env]
  omega

/-- Only bit lengths of the free pointer and the return PC enter the price.
In particular there is no multiplicative factor for the size of the table. -/
def addressWidth (p : Ports) (n L : ℕ) := p.free.size + L.size + (1+n*(n+2)) + n + 2
def wordBound (p : Ports) (n w L : ℕ) := width n w + addressWidth p n L + 2
def tickPrice (p : Ports) (n w L : ℕ) :=
  1 + 3*addressWidth p n L + (wordBound p n w L + 1)^2
def charge (p : Ports) (n w L : ℕ) :=
  (1 + leafCount n) * (32*(n+1)*(n+1) * tickPrice p n w L)

theorem width_eq (n w : ℕ) :
    width n w = 1 + n*(n+2) + (2*((n+1)*(w+n+3+n+6)) + n + 1) := rfl

theorem address_le (p : Ports) (n L : ℕ) : (max (stop p n) L).size ≤ addressWidth p n L := by
  have count : (leafCount n).size ≤ 1+n*(n+2) := by
    apply (MixedRadix.count_size n).trans
    unfold MixedRadix.codeBits
    gcongr
    omega
  have hn : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have prod : (leafCount n * n).size ≤ 1+n*(n+2)+n := by
    rw [Nat.size_le, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp count) (Nat.size_le.mp hn)
  have add {x y d : ℕ} (hx : x.size ≤ d) (hy : y.size ≤ d) : (x+y).size ≤ d+1 := by
    rw [Nat.size_le, pow_succ]
    have := Nat.size_le.mp hx
    have := Nat.size_le.mp hy
    omega
  unfold addressWidth
  rcases le_total (stop p n) L with h | h
  · rw [max_eq_right h]
    omega
  rw [max_eq_left h, stop, cursor, base]
  exact add (add (by omega) (by omega)) (by omega)

theorem window_width (p : Ports) (n w L : ℕ) :
    ((machineWindow p n w).env L).width ≤ wordBound p n w L :=
  Nat.add_le_add_right (Nat.add_le_add_left (address_le p n L) _) 2

theorem window_price (p : Ports) (n w L : ℕ) :
    (machineWindow p n w).unit L ≤ tickPrice p n w L := by
  have ha := address_le p n L
  have hw := window_width p n w L
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 ha) 1)
    (Nat.pow_le_pow_left (Nat.add_le_add_right hw 1) 2)

theorem Execution.paid (e : Execution (machineWindow p n w) L p w C b P s z) :
    run P (ticks n) s = PMF.pure z ∧
    PrefixBounds P s (ticks n) (stop p n) (wordBound p n w L) ∧
    z.time ≤ s.time + tickPrice p n w L * ticks n ∧
    z.time ≤ s.time + charge p n w L := by
  have first := e.span.time.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (window_price p n w L)) _)
  refine ⟨e.span.run, e.span.prefix.mono le_rfl (window_width ..), first, first.trans ?_⟩
  apply Nat.add_le_add_left
  rw [charge, ← Nat.mul_assoc, Nat.mul_comm (tickPrice ..)]
  exact Nat.mul_le_mul_right _ (ticks_le n)

#print axioms placed
#print axioms Execution.runs
#print axioms Execution.frame
#print axioms address_le
#print axioms Execution.paid

end CVPRelease.TinyScan
