import ExactCVP.ReleasePairEndFrame

/-! # The real call site and the endpoint frame of the trial -/
namespace CVPRelease.PairEnd

open LinftySVP.Algorithm (Memory State Program bits run run_add WellFormed)
open LinftySVP.Algorithm.Structured (SameOutside)
open OrientFork (Request Raw Registers read)
open OrientSwitch (High)
open OrderFrame (image)
open FlagImage (Local)
open Spec (Coeff)

variable {m n : ℕ} {r : Request m n} {P Z : Program} {s a b y z : State}
    {x : Coeff n} {u v : Memory}

/-- Rebasing changes just word 129 of the installed bank. -/
theorem rebase (h : Registers r u) {f : ℕ} (ptr : v 129 = (f : ℤ))
    (same : ∀ i, 120 ≤ i → i ≤ 131 → i ≠ 129 → v i = u i) :
    Registers {r with F := f} v := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ptr, ?_, ?_⟩ <;>
    rw [same _ (by decide) (by decide) (by decide)]
  exacts [h.rows,h.cols,h.q,h.h,h.u,h.v,h.x,h.y,h.shift,h.matrix,h.target]

def saveFee (r : Request m n) (u : Memory) := frameFee r.F (bits (u 257))
def setupFee (r : Request m n) (u : Memory) := transferFee r + saveFee r u

theorem five_le (r : Request m n) (u : Memory) : 5 ≤ saveFee r u :=
  Nat.le_mul_of_pos_left _ (by omega)

theorem setup_ticks (r : Request m n) (u : Memory) : 18 ≤ setupFee r u :=
  Nat.add_le_add (show 13 ≤ transferFee r from Nat.le_mul_of_pos_left _ (by omega)) (five_le r u)

/-- The transfer and the save occur before any random choice. -/
structure Start (P Z : Program) (r : Request m n) (s a b : State) : Prop where
  copy : ScheduleRAM.Return P (ops r.c) (width r) 13 writes s a
  installed : Installed r s.mem a.mem
  save : Step P pushOps r.F (bits (s.mem 257)) r.F a b
  next : b.pc = s.pc+18
  here : Guest.Placed P b.pc (OrientLink.program b.pc Z)
  after : Guest.Placed P (b.pc+(7047+32*Z.length)) (image popOps)
  raw : Raw (nested r) b.mem
  high : High (nested r)
  clean : Guest.Clean (r.F+1) b.mem
  saved : b.mem r.F = s.mem 257
  prior : ∀ i, 265 ≤ i → i < r.F → b.mem i = s.mem i
  paid : Local P s b (setupFee r s.mem)

theorem Start.run_eq (h : Start P Z r s a b) : run P 18 s = PMF.pure b := by
  rw [show 18 = 13+5 from rfl, run_add, h.copy.run_eq, PMF.pure_bind, h.save.path.run_eq]

theorem start (e : Entry r s.mem) (pos : 0 < r.c.q) (live : s.halted = false)
    (here : Guest.Placed P s.pc (program s.pc r.c Z)) :
    ∃ a b, Start P Z r s a b := by
  obtain ⟨first, second, call, last⟩ := placement here
  obtain ⟨a, copy, out, paid⟩ := transfer e pos live first
  have high := e.free
  have link : a.mem 257 = s.mem 257 := out.frame _ (by decide)
  obtain ⟨_, checked, saved, ptr⟩ := push_checked high out.raw.regs.free (congrArg bits link).le
  obtain ⟨b, save, eq⟩ := step checked rfl copy.live (by rw [copy.next]; exact second)
  rw [← eq] at saved ptr
  have loc : b.pc = s.pc+18 := by rw [save.next, copy.next]
  have keep (i : ℕ) (lo : 265 ≤ i) (ne : i ≠ r.F) : b.mem i = s.mem i :=
    (save.path.frame i (by rw [mem_cells]; omega)).trans (out.frame i (by rw [mem_writes]; omega))
  have prior (i : ℕ) (lo : 265 ≤ i) (hi : i < r.F) := keep i lo hi.ne
  have bank := rebase out.raw.regs ptr
    (fun i _ _ _ => save.path.frame i (by rw [mem_cells]; omega))
  refine ⟨a, b, copy, out, save, loc, by rw [loc]; exact call, by rw [loc]; exact last,
    e.raw pos (Nat.le_succ _) bank prior, ?_, ?_, saved.trans link, prior, paid.join save.paid⟩
  · have h := e.high
    exact ⟨h.left,h.right,h.shift,h.matrix,h.target⟩
  · intro j hj
    exact (keep j (by omega) (by omega)).trans (e.clean j (by omega))

/-- The ceiling is evaluated at the real search frontier, including
the single word reserved for the caller. -/
def limit (r : Request m n) := OrientLink.limit (nested r)

/-- Full postcondition on the original instance. Raw includes the readbacks
and the restored bank. The cursor on exit is in 225, not in that bank. -/
structure Return (r : Request m n) (Z : Program) (s : State) (x : Coeff n) (z : State) : Prop where
  pc : z.pc = s.pc + (7070+32*Z.length)
  live : z.halted = false
  wf : WellFormed z
  raw : Raw r z.mem
  high : High r
  link : z.mem 257 = s.mem 257
  prior : ∀ i, 265 ≤ i → i < r.F → z.mem i = s.mem i
  pointer : z.mem 217 = ((z.mem 217).toNat : ℤ)
  cursor : z.mem 225 = ((z.mem 225).toNat : ℤ)
  base : 265 ≤ (z.mem 217).toNat
  low : r.F+1 ≤ (z.mem 225).toNat
  upper : (z.mem 225).toNat ≤ limit r
  room : (z.mem 217).toNat + n ≤ (z.mem 225).toNat
  row : Edge.RowAt z.mem (z.mem 217).toNat x
  fit : Edge.Fits (r.inputBits+1+2) x
  clean : Guest.Clean (z.mem 225).toNat z.mem

theorem Return.read_eq (h : Return r Z s x z) : read n z.mem = x := funext h.row

theorem Return.span (h : Return r Z s x z) :
    ∃ p f : ℕ, z.mem 217 = (p : ℤ) ∧ z.mem 225 = (f : ℤ) ∧
      265 ≤ p ∧ r.F < f ∧ p+n ≤ f ∧ f ≤ limit r ∧
      Edge.RowAt z.mem p x ∧ Guest.Clean f z.mem :=
  ⟨_, _, h.pointer, h.cursor, h.base, h.low, h.room, h.upper, h.row, h.clean⟩

/-- The signed inequalities apply even when n is zero. -/
theorem Return.signed (h : Return r Z s x z) :
    265 ≤ z.mem 217 ∧ (r.F : ℤ) < z.mem 225 ∧ z.mem 217 + n ≤ z.mem 225 ∧
      z.mem 225 ≤ (limit r : ℤ) ∧
      ∀ i : Fin n, 265 ≤ z.mem 217 + i.val ∧ z.mem 217 + i.val < z.mem 225 ∧
        z.mem (z.mem 217 + i.val).toNat = x i := by
  obtain ⟨p, f, ptr, top, lo, ge, room, bound, row, _⟩ := h.span
  rw [ptr, top]
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  intro i
  exact ⟨by omega, by omega, by rw [← Nat.cast_add, Int.toNat_natCast]; exact row i⟩

/-- Only the endpoint frame of the full search is used. Even the contents
of 257 immediately before this five-instruction fragment are unrestricted. -/
theorem finish (e : Entry r s.mem) (pre : Start P Z r s a b)
    (out : OrientLink.Return (nested r) Z b x y) :
    ∃ z, Step P popOps r.F (bits (s.mem 257)) 257 y z ∧ Return r Z s x z := by
  have hi := e.free
  have held : y.mem r.F = s.mem 257 :=
    (out.frame.high _ hi (Nat.lt_succ_self _)).trans pre.saved
  obtain ⟨_, c, link, ptr⟩ := pop_checked hi out.raw.regs.free (congrArg bits held).le
  obtain ⟨z, last, eq⟩ := step c rfl out.live (by rw [out.pc]; exact pre.after)
  rw [← eq] at link ptr
  have f := last.path.frame
  have same (i : ℕ) (h : 265 ≤ i) : z.mem i = y.mem i := f _ (by rw [mem_cells]; omega)
  have prior (i : ℕ) (lo : 265 ≤ i) (up : i < r.F) : z.mem i = s.mem i :=
    (same i lo).trans ((out.frame.high i lo (Nat.lt_succ_of_lt up)).trans (pre.prior i lo up))
  have reg := rebase out.raw.regs ptr (fun i _ _ _ => f i (by rw [mem_cells]; omega))
  have wf := Verdict.run_wellFormed P 5 out.wf
    (t := z) (by rw [last.path.run_eq, PMF.mem_support_pure_iff])
  have base := out.ptr
  have low : r.F+1 ≤ (y.mem 225).toNat := out.low
  refine ⟨z, last, ?_, last.path.live, wf, e.raw out.raw.pos le_rfl reg prior, e.high,
    link.trans held, prior, ?_, ?_, ?_, ?_, ?_, ?_, ?_, out.fit, ?_⟩
  · rw [last.next, out.pc, pre.next]; omega
  · rw [f 217 (by decide)]; omega
  · rw [f 225 (by decide)]; omega
  · rw [f 217 (by decide)]; exact base
  · rw [f 225 (by decide)]; exact low
  · rw [f 225 (by decide)]; exact out.high
  · rw [f 217 (by decide), f 225 (by decide)]; exact out.room
  · rw [f 217 (by decide)]
    exact fun i => (same _ (by omega)).trans (out.row i)
  · rw [f 225 (by decide)]
    exact fun i h => (same _ (by omega)).trans (out.clean i h)

#print axioms start
#print axioms Start.run_eq
#print axioms Return.read_eq
#print axioms Return.span
#print axioms Return.signed
#print axioms finish
end CVPRelease.PairEnd
