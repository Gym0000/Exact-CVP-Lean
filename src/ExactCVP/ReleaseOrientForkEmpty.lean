import ExactCVP.ReleaseOrientForkCall

/-! # Width-free empty products and arbitrary list widths -/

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

open CVPRelease.Flow (Exit Segment)
open FlagImage (Stage)
variable {r : Request m n} {k L pc : ℕ} {body : Text} {P Z : Program} {T : ℕ → ℕ}
  {s z y : State}

variable {cap : Caps} {ν : PMF (Exit (Replies n))} {μ : PMF (Exit (Coeff n))}

/-- A proof-only width. The caller does not scan the lists to find it. -/
def listBits (xs : List (Coeff n)) : ℕ :=
  xs.foldr (fun x b => max (Finset.univ.sup (fun i => bits (x i))) b) 0

theorem list_fits {xs : List (Coeff n)} {x : Coeff n} (mem : x ∈ xs) : Fits (listBits xs) x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.mem_cons] at mem
    intro i
    change bits (x i) ≤ max (Finset.univ.sup (fun j => bits (y j))) (listBits ys)
    rcases mem with rfl | mem
    · exact (Finset.le_sup (f := fun j => bits (x j)) (Finset.mem_univ i)).trans (le_max_left ..)
    · exact (ih mem i).trans (le_max_right ..)

def Request.inputBits (r : Request m n) := max (listBits r.xs) (listBits r.ys)

theorem Request.fits (r : Request m n) : Width r r.inputBits :=
  ⟨fun _ h i => (list_fits h i).trans (le_max_left ..),
    fun _ h i => (list_fits h i).trans (le_max_right ..)⟩

/-- Comparing two certificates for the same actual fragment at the same
duration allows us to sharpen the operand window independently. -/
theorem same_result {W V : Window} {t : Text} {a u v : Memory} {j : ℕ}
    (first : Steps W t a u j) (second : Steps V t a v j) : u = v := by
  let start : State := ⟨0, a, false, 0, 0⟩
  let host := fragment ctl (lowered t) 0
  obtain ⟨x, xm, _, _, left⟩ := first start rfl
  obtain ⟨y, ym, _, _, right⟩ := second start rfl
  have eq := (left host rfl (At.self host) _ le_rfl).run.symm.trans
    (right host rfl (At.self host) _ le_rfl).run
  have same : x = y := (PMF.mem_support_pure_iff ..).mp (by
    rw [← eq, PMF.mem_support_pure_iff])
  exact xm.symm.trans ((congrArg (fun t : State => t.mem) same).trans ym)

/-- For an empty product, drop even the bound on coordinates in the
other list. The actual empty traversal reads no such operands. -/
theorem empty_exact (body : Text) {u : Memory} (a : Raw r u) (empty : r.u = 0 ∨ r.v = 0) :
    ∃ v, ExactRun (r.window 0) (program body) u v r.sparseTicks (writes r) ∧ Searched r v := by
  have small := (empty_ticks empty).1
  have room := a.layout.room 0
  obtain ⟨x, first, test⟩ := front_exact a room
  have last : r.stop ≤ (r.window 0).hi := r.room small
  obtain ⟨b, init, input, _⟩ := prepare_exact test.raw room last
  obtain ⟨v, path, _⟩ := SparsePairs.bypass (a.layout.search last) input.args
    (room.test.data (OrientTest.width_left ..)) (room.test.data (OrientTest.width_right ..)) empty
  have zero : r.count = 0 := Nat.mul_eq_zero.mpr empty
  have steps : Steps (r.window 0) SparsePairs.searchText b v (SparsePairs.searchTicks r.count m n) := by
    rw [zero, SparsePairs.no_pair_ticks]; exact path.steps
  have branch := Steps.ifTrue (r := r[210]) (b := denseArm body)
    (test.on.mpr small) room.test.bank (test.word _) (init.steps.seq steps)
  have full : Steps (r.window 0) (program body) u v r.sparseTicks := first.steps.seq branch
  obtain ⟨v', wide, out⟩ := program_exact body a r.fits small
  have eq := same_result full wide.steps
  subst v'
  exact ⟨v, ⟨full, wide.frame, wide.writes⟩, out⟩

theorem empty_placed (a : Raw r s.mem) (empty : r.u = 0 ∨ r.v = 0)
    (live : s.halted = false) (put : At P s.pc (code body s.pc)) (limit : exitPC body s.pc ≤ L) :
    ∃ y, SparseReturn r body 0 L P s y ∧
      run P (5*(n-hot r.c n)+8*n+63) s = PMF.pure y ∧
      y.mem 217 = (r.F : ℤ) ∧ y.mem 225 = ((r.F+n : ℕ) : ℤ) ∧
      RowAt y.mem r.F (0 : Coeff n) ∧ y.mem 215 = 0 ∧ y.mem 33 = 0 ∧ y.mem 220 = 0 ∧
      (Guest.Clean (r.F+n) s.mem → ∀ (cap : Caps) (Z : Program) (T : ℕ → ℕ),
        Call r body 0 L cap Z T P s (PMF.pure ⟨0, y, r.sparseTicks⟩)) := by
  obtain ⟨v, path, out⟩ := empty_exact body a empty
  rw [exit_eq] at limit
  obtain ⟨y, paid, pc, mem⟩ := pay (post := fun x => x = v) path rfl live put limit
  subst v
  have h : SparseReturn r body 0 L P s y := ⟨paid, pc.trans (exit_eq ..).symm, out, path.writes, path⟩
  obtain ⟨_, ticks, stop, ans⟩ := empty_ticks empty
  have zero : r.count = 0 := Nat.mul_eq_zero.mpr empty
  have base : r.bases.answer = r.F := by simp [Request.bases, zero]
  obtain ⟨row, idx, score⟩ := out.result.empty zero
  have count := out.result.endpoints.1
  change y.mem 215 = (r.count : ℤ) at count
  rw [zero, Nat.cast_zero] at count
  exact ⟨y, h, ticks ▸ paid.span.run, by rw [out.ptrs.answer, base], by rw [out.ptrs.tail, stop],
    base ▸ row, count, idx, score, fun clean cap Z T => by
      rw [← ans]
      exact h.call (stop.symm ▸ clean) cap Z T⟩

#print axioms listBits
#print axioms Request.fits
#print axioms same_result
#print axioms empty_exact
#print axioms empty_placed

end CVPRelease.OrientFork

