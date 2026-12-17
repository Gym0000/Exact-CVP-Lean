import ExactCVP.ReleaseBackRAMLoop

/-! # Arbitrary placement, instruction bounds and logarithmic time -/

namespace CVPRelease.BackRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table Vec Small)
open Edge (Fits)
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits, State → MachineState,
  Program → Code, run → execute

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {W : Window} {p : Ports} {n k w H L : ℕ} {A : Table n} {b o : Vec n}
  {P : Code} {s z : MachineState}

/-- A physical return in the caller. The charged span and every prefix
refer to the same placement, starting state and exact instruction count. -/
structure Returned (W : Window) (L : ℕ) (P : Code) (s z : MachineState)
    (p : Ports) (n k : ℕ) : Prop where
  next : z.pc = s.pc + 57
  live : z.halted = false
  span : Span W L P s z (backTicks n k)
  writesAt : WritePrefix P s (backTicks n k) (writes p.out n)
  frame : ∀ j ≤ backTicks n k, ∀ u ∈ (execute P j s).support,
    SameOutside (writes p.out n) s.mem u.mem
  unchanged : SameOutside (writes p.out n) s.mem z.mem

theorem back_placed (l : Layout W p n) (hk : k ≤ n) (h : Input p k A b o s.mem)
    (small : Small w A b o) (wide : width n w p.stride ≤ (W.env 0).width)
    (live : s.halted = false) (code : At P s.pc (backProgram s.pc)) (limit : s.pc + 57 ≤ L) :
    ∃ z, Returned W L P s z p n k ∧ Solved p k w A b o z.mem ∧
      Chunks.Follows P s (backLog p A b o hk) := by
  obtain ⟨a, path, done⟩ := back_exact l hk h small wide
  obtain ⟨z, pc, running, result, span, _, wr, frame⟩ :=
    path.placed (post := fun t => Solved p k w A b o t ∧ SameOutside (writes p.out n) s.mem t)
      ⟨done, path.frame⟩ P s rfl live code L limit
  exact ⟨z, ⟨pc, running, span, wr, frame, result.2⟩, result.1, path.accesses P s rfl live code⟩

/-- With this window there is no separate operand-width hypothesis. -/
def window (H n w stride : ℕ) : Window := ⟨258, H, width n w stride, by decide⟩

def wordBound (H L n w stride : ℕ) :=
  2*((n+1)*(w+n+6)) + n + stride.size + (max H L).size + 2

def tickPrice (H L n w stride : ℕ) :=
  1 + 3*(max H L).size + (wordBound H L n w stride + 1)^2

def charge (H L n k w stride : ℕ) :=
  tickPrice H L n w stride * (6*n + k*(10*n+30) + 12)

theorem window_fits (H n w stride : ℕ) :
    width n w stride ≤ ((window H n w stride).env 0).width := by
  simp only [window, Window.env]
  omega

theorem window_width (H L n w stride : ℕ) :
    ((window H n w stride).env L).width = wordBound H L n w stride := rfl

theorem window_price (H L n w stride : ℕ) :
    (window H n w stride).unit L = tickPrice H L n w stride := rfl

/-- The exact deterministic run, polynomial operand bound and time bound
for the chosen window. H is an exclusive address limit and L bounds the
return PC. No price term depends on the old output or scratch words. -/
structure Paid (H L w : ℕ) (P : Code) (s z : MachineState) (p : Ports) (n k : ℕ) :
    Prop extends Returned (window H n w p.stride) L P s z p n k where
  run_eq : execute P (backTicks n k) s = PMF.pure z
  words : LinftySVP.Algorithm.LinkedBounds.PrefixBounds P s (backTicks n k) H
    (wordBound H L n w p.stride)
  time : z.time ≤ s.time + charge H L n k w p.stride

theorem back_paid (l : Layout (window H n w p.stride) p n) (hk : k ≤ n)
    (h : Input p k A b o s.mem) (small : Small w A b o)
    (live : s.halted = false) (code : At P s.pc (backProgram s.pc)) (limit : s.pc + 57 ≤ L) :
    ∃ z, Paid H L w P s z p n k ∧ Solved p k w A b o z.mem ∧
      Chunks.Follows P s (backLog p A b o hk) := by
  obtain ⟨z, path, done, obs⟩ := back_placed l hk h small (window_fits ..) live code limit
  refine ⟨z, ⟨path, path.span.run, path.span.prefix, ?_⟩, done, obs⟩
  rw [charge, ← ticks_eq]
  exact path.span.time

def targetView (s : Mem) (p : Ports) (n : ℕ) : Vec n :=
  fun i => s (p.target+i.val*p.stride)

def offsetView (s : Mem) (p : Ports) (n : ℕ) : Vec n :=
  fun i => if p.shifted then s (p.off+i.val) else 0

/-- Entry using only memory, including a flat width bound for the matrix.
Only the strided words are required to fit. In zero mode no offset words
or offset pointer are needed. -/
theorem back_from_memory (l : Layout (window H n w p.stride) p n) (hk : k ≤ n)
    (args : Args p n k s.mem) (matrix : Edge.RegionFits s.mem p.matrix (n*n) w)
    (target : ∀ i : Fin n, wordBits (s.mem (p.target+i.val*p.stride)) ≤ w)
    (shift : p.shifted = true → Edge.RegionFits s.mem p.off n w)
    (live : s.halted = false) (code : At P s.pc (backProgram s.pc)) (limit : s.pc + 57 ≤ L) :
    ∃ z, Paid H L w P s z p n k ∧
      Solved p k w (Edge.tableView s.mem p.matrix n n) (targetView s.mem p n)
        (offsetView s.mem p n) z.mem := by
  have h : Input p k (Edge.tableView s.mem p.matrix n n) (targetView s.mem p n)
      (offsetView s.mem p n) s.mem := ⟨args, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have ho : Fits w (offsetView s.mem p n) := by
    intro i
    rw [offsetView]
    split
    · rename_i on
      exact shift on _ i.isLt
    · exact Nat.zero_le _
  obtain ⟨z, paid, done, _⟩ := back_paid l hk h ⟨matrix.rows, target, ho⟩ live code limit
  exact ⟨z, paid, done⟩

#print axioms back_placed
#print axioms back_paid
#print axioms back_from_memory

end CVPRelease.BackRAM
