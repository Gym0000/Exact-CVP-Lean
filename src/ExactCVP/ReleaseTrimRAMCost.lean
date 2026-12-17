import ExactCVP.ReleaseTrimRAMResult

/-! Width and fee for an arbitrary placement. The address contribution
uses actual base pointers, stride, length, and entry PC. -/
namespace CVPRelease.TrimRAM
open LinftySVP.Algorithm.Structured (SameOutside Op)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun)
open Split (IntTable)
open LinftySVP.Algorithm (Memory bits addressBits Program State run bits_add_bound bits_mul_bound bits_sub_bound)

open LinftySVP.Algorithm.Structured (At)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open Spec (Basis Coeff)
variable {W : Window} {s y : Memory} {c : Params} {u w k : ℕ} {f : Fin u → ℤ}
variable {src dst n : ℕ} {Z : IntTable u n} {is : List (Fin u)}

def stepBound (c : Params) (u n : ℕ) := (u+1)*(16*n+5*c.exp+32)

theorem tick_bound (c : Params) (f : Fin u → ℤ) (n : ℕ) :
    ticks c f n ≤ stepBound c u n := by
  have len := Nat.mul_le_mul_right n (selected_le c f)
  have a : minTicks u ≤ 11*u+8 := by
    unfold minTicks ScoreRAM.minTicks
    split <;> omega
  have b : cutTicks c (survivors c f).length ≤ 4 := by unfold cutTicks; split <;> omega
  unfold ticks filterTicks indexTicks powerTicks scanTicks gatherTicks stepBound
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add u _ 32, Nat.mul_add u (16*n), Nat.mul_left_comm u 16]
  omega

/-- Highest exclusive endpoint of the four actual buffers. -/
def top (c : Params) (src dst u n : ℕ) :=
  max (max (c.scores+u) (c.ids+u)) (max (src+u*n) (dst+u*n))

def window (c : Params) (src dst u n w : ℕ) : Window :=
  ⟨258, top c src dst u n, c.exp + 3*w + n.size + 10, by decide⟩

/-- Pairwise separation is only required when a buffer is written. -/
structure Separated (c : Params) (src dst u n : ℕ) : Prop where
  scoreHigh : 258 ≤ c.scores
  idsHigh : 258 ≤ c.ids
  srcHigh : 258 ≤ src
  dstHigh : 258 ≤ dst
  free : Disjoint (rg c.scores u) (rg c.ids u)
  sourceIDs : Disjoint (rg src (u*n)) (rg c.ids u)
  sourceOut : Disjoint (rg src (u*n)) (rg dst (u*n))
  scoreOut : Disjoint (rg c.scores u) (rg dst (u*n))
  idsOut : Disjoint (rg c.ids u) (rg dst (u*n))

theorem Separated.layout (h : Separated c src dst u n) (w : ℕ) :
    TableLayout (window c src dst u n w) c src dst u n w := by
  refine ⟨⟨h.scoreHigh, h.idsHigh, ?_, ?_, h.free, ?_⟩, h.srcHigh, h.dstHigh, ?_, ?_, ?_,
    h.sourceIDs, h.sourceOut, h.scoreOut, h.idsOut⟩ <;> simp only [window, top] <;> omega

def addrWidth (c : Params) (src dst u n pc : ℕ) :=
  c.scores.size + c.ids.size + src.size + dst.size + u.size + n.size + pc.size + 8

def wordBound (c : Params) (src dst u n w pc : ℕ) :=
  c.exp + 3*w + n.size + 12 + addrWidth c src dst u n pc

def fee (c : Params) (src dst u n w pc : ℕ) :=
  1 + 3*addrWidth c src dst u n pc + (wordBound c src dst u n w pc + 1)^2

def timeBound (c : Params) (src dst u n w pc : ℕ) :=
  fee c src dst u n w pc * stepBound c u n

theorem size_sum (a b : ℕ) : (a+b).size ≤ a.size+b.size+1 := by
  change bits ((a+b : ℕ) : ℤ) ≤ _
  rw [Nat.cast_add]
  exact bits_add_bound _ _ (show bits (a : ℤ) ≤ a.size+b.size from Nat.le_add_right ..)
    (show bits (b : ℤ) ≤ a.size+b.size from Nat.le_add_left ..)

theorem size_prod (a b : ℕ) : (a*b).size ≤ a.size+b.size := by
  change bits ((a*b : ℕ) : ℤ) ≤ _
  rw [Nat.cast_mul]
  exact bits_mul_bound _ _

theorem addr_width (c : Params) (src dst u n pc : ℕ) :
    addressBits (max (top c src dst u n) (pc+83)) ≤ addrWidth c src dst u n pc := by
  have m (a b : ℕ) : (max a b).size ≤ max a.size b.size := by
    rcases le_total a b with ab | ba
    · rw [max_eq_right ab]
      exact le_max_right ..
    · rw [max_eq_left ba]
      exact le_max_left ..
  change Nat.size (max (top c src dst u n) (pc+83)) ≤ _
  apply (m ..).trans
  unfold top addrWidth
  have := size_sum pc 83
  have z : Nat.size 83 = 7 := by decide
  have := m (c.scores+u) (c.ids+u)
  have := m (src+u*n) (dst+u*n)
  have := m (max (c.scores+u) (c.ids+u)) (max (src+u*n) (dst+u*n))
  have := size_sum c.scores u
  have := size_sum c.ids u
  have := size_sum src (u*n)
  have := size_sum dst (u*n)
  have := size_prod u n
  omega

theorem price_bound (c : Params) (src dst u n w pc : ℕ) :
    ((window c src dst u n w).env (pc+83)).width ≤ wordBound c src dst u n w pc ∧
      (window c src dst u n w).unit (pc+83) ≤ fee c src dst u n w pc := by
  have addr := addr_width c src dst u n pc
  have width : ((window c src dst u n w).env (pc+83)).width ≤ wordBound c src dst u n w pc := by
    simp only [window, Window.env, wordBound]
    omega
  exact ⟨width, Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 addr) 1)
    (Nat.pow_le_pow_left (Nat.add_le_add_right width 1) 2)⟩

/-- The real caller execution includes every branch and loop transfer.
The payload frame only covers the number of words actually returned. -/
structure Returned (c : Params) (src dst n w : ℕ) (f : Fin u → ℤ)
    (P : Program) (a b : State) : Prop where
  run_eq : run P (ticks c f n) a = PMF.pure b
  next : b.pc = a.pc + 83
  live : b.halted = false
  steps : ticks c f n ≤ stepBound c u n
  words : PrefixBounds P a (ticks c f n) (top c src dst u n) (wordBound c src dst u n w a.pc)
  time : b.time ≤ a.time + timeBound c src dst u n w a.pc
  write : WritePrefix P a (ticks c f n) (footprint c f dst n)
  frame : ∀ j ≤ ticks c f n, ∀ y ∈ (run P j a).support, SameOutside (footprint c f dst n) a.mem y.mem

variable {P : Program} {a : State}

theorem placed (l : Separated c src dst u n) (h : Input c f a.mem) (fit : Bounds c f w)
    (rows : Rows src dst Z a.mem) (values : FitsTable w Z) (live : a.halted = false)
    (code : At P a.pc (trimProgram a.pc)) :
    ∃ b, Returned c src dst n w f P a b ∧ Output c src dst f Z b.mem := by
  obtain ⟨_, path, out⟩ := trim_exact (l.layout w) h fit rows values
  obtain ⟨b, pc, running, result, span, time, wr, fr⟩ :=
    path.placed (post := Output c src dst f Z) out P a rfl live code (a.pc+83) le_rfl
  obtain ⟨width, price⟩ := price_bound c src dst u n w a.pc
  have rate := tick_bound c f n
  exact ⟨b, ⟨span.run, pc, running, rate, span.prefix.mono le_rfl width,
    time.trans (Nat.add_le_add_left (Nat.mul_le_mul price rate) _), wr, fr⟩, result⟩

variable {p : ℕ} {A : Basis p n} {t : Fin p → ℚ} {margin : ℚ}
  {xs : List (Coeff n)} {g : Fin xs.length → ℤ}

theorem trim_placed (l : Separated c src dst xs.length n) (h : Input c g a.mem)
    (fit : Bounds c g w) (rows : Rows src dst xs.get a.mem) (values : FitsTable w xs.get)
    (rep : Represents c A t margin xs g) (live : a.halted = false)
    (code : At P a.pc (trimProgram a.pc)) :
    ∃ b, Returned c src dst n w g P a b ∧ Result c src dst A t margin xs g b.mem := by
  obtain ⟨b, ret, out⟩ := placed l h fit rows values live code
  exact ⟨b, ret, out.result rep⟩

#print axioms price_bound
#print axioms trim_placed
end CVPRelease.TrimRAM
