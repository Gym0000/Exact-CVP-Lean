import ExactCVP.ReleaseCorrFuelNormalize

/-! # Compute the product in register 220

The library layout has a destination descriptor shared by its two passes.
We compute the exclusive end of the source for this descriptor. Only the
first pass is executed, so nothing at or beyond that end is reserved.
-/

namespace CVPRelease.CorrFuel

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add Instr)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {W : Window} {s u : Memory} {m n p : ℕ} {A : Basis m n}

structure Header (m n p : ℕ) (s : Memory) : Prop where
  rows : s 120 = (m : ℤ)
  cols : s 121 = (n : ℤ)
  base : s 130 = (p : ℤ)

def prep : Ops :=
  [.mul r[210] r[120] r[121], .const r[211] 2, .add r[211] r[130] r[211],
   .add r[212] r[210] r[210], .add r[212] r[211] r[212]]

def productText : Text := .seq (block prep) DenomRAM.pass1
def productWrites : Finset ℕ := {210,211,212} ∪ DenomRAM.firstWrites
def productTicks (m n : ℕ) := 5 + DenomRAM.firstTicks (m*n)

theorem mem_product {i : ℕ} : i ∈ productWrites ↔
    (210 ≤ i ∧ i ≤ 212) ∨ (20 ≤ i ∧ i ≤ 23) ∨ i = 220 ∨ i = 256 := by
  rw [productWrites, Finset.mem_union, DenomRAM.mem_first]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

theorem prep_run (src : 257 < p) (endp : p+2+3*(m*n) ≤ W.hi)
    (width : m+n ≤ (W.env 0).width) (args : Header m n p s) :
    Runs W (block prep) s 5 {210,211,212}
      (DenomRAM.Args (p+2) (p+2+2*(m*n)) (m*n)) := by
  have wm : addressBits m ≤ (W.env 0).width := (Setup.size_self m).trans (by omega)
  have wn : addressBits n ≤ (W.env 0).width := (Setup.size_self n).trans (by omega)
  have wp : addressBits p ≤ (W.env 0).width := address_word (by omega)
  have two : bits (2:ℤ) ≤ (W.env 0).width := address_word (i := 2) (by omega)
  have wa : bits ((p:ℤ)+2) ≤ (W.env 0).width := by
    exact_mod_cast (show bits ((p+2:ℕ):ℤ) ≤ (W.env 0).width from address_word (by omega))
  have wc : bits ((m:ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]; exact address_word (by omega)
  have wd : bits ((m:ℤ)*n+m*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add]; exact address_word (by omega)
  refine Runs.block prep ?_ ?_ ?_
  · simp [prep, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, args.rows, args.cols, args.base,
      wm, wn, wp, two, wa, wc, wd]
    omega
  · simp [prep, writesIn, Named.Op.lower, writeAddress]
  · constructor <;> simp [prep, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      args.rows, args.cols, args.base, two_mul]

open GridRAM (Traffic direct)
open Chunks (Access)

theorem asRuns {t : Text} {k : ℕ} {E : Finset ℕ} {post : Memory → Prop} {es : List Access}
    (h : Traffic W t s k E post es) : Runs W t s k E post := by
  obtain ⟨u,log,path,bound,out,_⟩ := h
  exact ⟨u,log.length,path.steps,bound,out,path.frame,path.writes⟩

/-- A fragment containing no indirect operations leaves the list of
observed transfers unchanged, regardless of the duration of its loops. -/
theorem direct_tail {t r : Text} {k j : ℕ} {E F : Finset ℕ}
    {post next : Memory → Prop} {es : List Access}
    (h : Traffic W t s k E post es)
    (test : ∀ pc, (fragment ctl (lowered r) pc).all direct = true)
    (tail : ∀ u, SameOutside E s u → post u → Runs W r u j F next) :
    Traffic W (.seq t r) s (k+j) (E ∪ F) next es := by
  simpa only [List.append_nil] using
    h.seq (fun u fr out => Traffic.of_direct (tail u fr out) test)

/-- Indirect transfers of the entire standalone call in chronological order.
The +2 skips the dimensions and the +1 selects the denominator. -/
def reads (p : ℕ) (A : Basis m n) : List Access :=
  (List.range (m*n)).reverse.map fun j =>
    .read (p+2+2*j+1) (if h : j < m*n then ((entries A ⟨j,h⟩).den : ℤ) else 0)

theorem reads_length (p : ℕ) (A : Basis m n) : (reads p A).length = m*n := by
  simp [reads]

theorem first_reads (p : ℕ) (A : Basis m n) :
    (DenomRAM.firstLog (p+2) (pairs A)).filterMap id = reads p A := by
  let f : ℕ → Access := fun j =>
    .read (p+2+2*j+1) (if h : j < m*n then ((entries A ⟨j,h⟩).den : ℤ) else 0)
  have loop (j : ℕ) (le : j ≤ m*n) :
      (Edge.loopLog (DenomRAM.factorLog (p+2) (pairs A)) j le).filterMap id =
        (List.range j).reverse.map f := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.map_append]
      have head : f j = .read (p+2+2*j+1) ((pairs A ⟨j,le⟩).den : ℤ) := by
        dsimp only [f]
        rw [dite_eq_left (show j < m*n from le)]
        rfl
      rw [List.map_singleton, head]
      exact congrArg (List.cons _) (ih (Nat.le_of_succ_le le))
  exact loop (m*n) le_rfl

theorem product_traffic (src : 257 < p) (endp : p+2+3*(m*n) ≤ W.hi)
    (dims : m+n ≤ (W.env 0).width) (width : m*n*Grid.entryBits A ≤ W.width)
    (args : Header m n p s) (data : WordsAt s p (Spec.basisFields A)) :
    Traffic W productText s (productTicks m n) productWrites
      (fun v => v 220 = (SquareQuery.common A : ℤ)) (reads p A) := by
  have head := Traffic.of_direct (prep_run src endp dims args) (fun _ => rfl)
  refine head.seq (fs := reads p A) ?_
  intro v fr desc
  have kept : WordsAt v p (Spec.basisFields A) := by
    apply wordsAt_frame data fr
    apply Finset.disjoint_left.mpr
    intro i hi hr
    rw [mem_rg] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    omega
  have layout : DenomRAM.Layout W (p+2) (p+2+2*(m*n)) (m*n) :=
    ⟨by omega, by omega, by omega, by omega, apart_disjoint (.inl le_rfl)⟩
  obtain ⟨_, path, out⟩ := DenomRAM.pass1_exact layout (ready desc kept)
    (DenomRAM.fits_env (fits A) width)
  have obs := DenomRAM.pass1_accesses layout (ready desc kept) (DenomRAM.fits_env (fits A) width)
  exact ⟨_,_,by rw [DenomRAM.firstLog_length]; exact path,
    (DenomRAM.firstLog_length ..).le,by rw [← product_common]; exact out.live.acc,
    obs,first_reads p A⟩

theorem product_run (src : 257 < p) (endp : p+2+3*(m*n) ≤ W.hi)
    (dims : m+n ≤ (W.env 0).width) (width : m*n*Grid.entryBits A ≤ W.width)
    (args : Header m n p s) (data : WordsAt s p (Spec.basisFields A)) :
    Runs W productText s (productTicks m n) productWrites
      (fun v => v 220 = (SquareQuery.common A : ℤ)) :=
  asRuns (product_traffic src endp dims width args data)

#print axioms productText
#print axioms prep_run
#print axioms first_reads
#print axioms product_traffic
#print axioms product_run

end CVPRelease.CorrFuel
