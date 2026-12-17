import ExactCVP.ReleaseWarmClearLaw

/-!
# Packed warm returns need no additional register initialization

For the packed ABI the two returned output cursors are separated by 2*m.
The second cursor gives the allocator start. The exhausted countdown is
zero and supplies the neutral operand of the pointer copy.
-/

namespace CVPRelease.WarmClear

open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun RowAt TableAt)
open Spec (Basis fractions rows)
open ActualTags (queries bitLift)

open WarmTargets (packed)
open LinftySVP.Algorithm (run_add)

def recoverOps : Ops :=
  [.const r[209] 2, .sub r[213] r[205] r[204],
   .ediv r[209] r[213] r[209], .sub r[213] r[205] r[207]]

def packedText : Text := .seq (block recoverOps) text
def packedWrites (f m n : ℕ) := insert 209 (footprint f m n)

theorem packed_clean : coinFree (lowered packedText) = true := rfl
theorem packed_size : (lowered packedText).size = 297 := rfl

variable {W : Window} {s u : Memory} {m n p b f a : ℕ} {P : Program} {x : State}
  {B : Basis m n} {t : Fin m → ℚ} {w : Fin n → Bool} {d : WarmTargets.Bases}

theorem recover_exact (low : 257 < a) (endp : a+2*m = f) (top : f ≤ W.hi)
    (l : s 204 = (a : ℤ)) (r : s 205 = (f : ℤ)) (zero : s 207 = 0) :
    ∃ u, ExactRun W (block recoverOps) s u 4 {209,213} ∧
      u 209 = (m : ℤ) ∧ u 213 = (f : ℤ) := by
  have wa : addressBits a ≤ (W.env 0).width := address_word (i := a) (by omega)
  have wf : addressBits f ≤ (W.env 0).width := address_word top
  have two : bits (2 : ℤ) ≤ (W.env 0).width := address_word (i := 2) (by omega)
  have wsub : bits ((f : ℤ) - a) ≤ (W.env 0).width := by
    rw [show (f : ℤ) - a = ((2*m : ℕ) : ℤ) by omega]
    exact address_word (by omega)
  have safe : safeBlock W recoverOps s := by
    simp [recoverOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, l, r, zero, wa, wf, two, wsub]
    omega
  have wr : writesIn {209,213} recoverOps s := by
    simp [recoverOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_, ?_⟩ <;>
    simp [recoverOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, l, r, zero]
  omega

theorem after_recover (place : WarmTargets.Layout W d m n) (h : WarmTargets.Result d b B t w s)
    (fr : SameOutside {209,213} s u) : WarmTargets.Result d b B t w u := by
  have high (i : ℕ) (lo : 257 < i) : u i = s i :=
    fr i (by rw [Finset.mem_insert, Finset.mem_singleton]; omega)
  have tape := place.tape.low
  exact ⟨⟨⟨(fr 200 (by decide)).trans h.regs.base, (fr 201 (by decide)).trans h.regs.len⟩,
    (fr 202 (by decide)).trans h.regs.matrix, (fr 203 (by decide)).trans h.regs.target,
    (fr 204 (by decide)).trans h.regs.left, (fr 205 (by decide)).trans h.regs.right,
    (fr 207 (by decide)).trans h.regs.count⟩,
    ⟨h.input.matrix.keep (fun i lo _ => high i (place.matrix.low.trans_le lo)),
     h.input.target.keep (fun i lo _ => high i (place.target.low.trans_le lo)),
     fun i => (high _ (by omega)).trans (h.input.tape i)⟩,
    h.left.keep (fun i lo _ => high i (place.left.low.trans_le lo)),
    h.right.keep (fun i lo _ => high i (place.right.low.trans_le lo)),
    h.leftBits, h.rightBits⟩

/-- No duplication of m, no pointer argument and no initial scratch words.
The canonical array lengths determine the entire allocation. -/
theorem packed_exact (low : 257 < p) (h : WarmTargets.Result (packed p m n) b B t w s)
    (fields : ∀ i j, WarmTargets.Fits b (B i j)) :
    let f := WarmTargets.limit p m n
    ∃ u, ExactRun (window f m n b) packedText s u (4+ticks m n) (packedWrites f m n) ∧
      Result (packed p m n) f b B t w u := by
  intro f
  let a := (packed p m n).left + 2*m
  have place := WarmTargets.packed_layout low m n b
  have top : f ≤ (window f m n b).hi := by
    change f ≤ limit f m n
    rw [limit_eq]; omega
  have la : 257 < a := place.left.low.trans_le (Nat.le_add_right ..)
  have endp : a+2*m = f := by simp only [a, f, packed, WarmTargets.limit]; omega
  have right : s 205 = (f : ℤ) := by
    rw [← endp]
    exact h.regs.right
  obtain ⟨v, prep, height, next⟩ := recover_exact la endp top h.regs.left right h.regs.count
  obtain ⟨u, path, out⟩ := warm_clear_exact place (f := f) le_rfl
    (after_recover place h prep.frame) fields height next
  have sub : ({209,213} : Finset ℕ) ⊆ packedWrites f m n := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [packedWrites, Finset.mem_insert, footprint, mem_writes, mem_bank]
    omega
  exact ⟨u, (prep.enlarge sub).seq (path.enlarge (Finset.subset_insert ..)), out⟩

theorem packed_runs (low : 257 < p) (h : WarmTargets.Result (packed p m n) b B t w s)
    (fields : ∀ i j, WarmTargets.Fits b (B i j)) :
    let f := WarmTargets.limit p m n
    Runs (window f m n b) packedText s (4+ticks m n) (packedWrites f m n)
      (Result (packed p m n) f b B t w) := by
  obtain ⟨_, path, out⟩ := packed_exact low h fields
  exact path.runs out

theorem packed_placed (low : 257 < p) (h : WarmTargets.Result (packed p m n) b B t w x.mem)
    (fields : ∀ i j, WarmTargets.Fits b (B i j))
    (live : x.halted = false) (here : At P x.pc (TapeRAM.image packedText x.pc)) :
    let f := WarmTargets.limit p m n
    ∃ y, CacheRAM.Charged (window f m n b) P x y packedText 297 (4+ticks m n)
        (packedWrites f m n) (Result (packed p m n) f b B t w) ∧
      DenomRAM.Billed P x y (4+ticks m n) ∧
      ∀ fuel, run P (4+ticks m n+fuel) x = run P fuel y := by
  obtain ⟨_, path, out⟩ := packed_exact low h fields
  obtain ⟨y, ret⟩ := CacheRAM.charge path out packed_size live here
  exact ⟨y, ret, QueryRAM.billed path packed_clean live here ret.deterministic ret.live,
    fun _ => by rw [run_add, ret.deterministic, PMF.pure_bind]⟩

#print axioms packedText
#print axioms packed_exact
#print axioms packed_runs
#print axioms packed_placed

end CVPRelease.WarmClear
