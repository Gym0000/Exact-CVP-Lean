import ExactCVP.ReleaseColdCacheCall

/-! # Advancing the allocator and returning both live bases -/
namespace CVPRelease.ColdCache

open LinftySVP.Algorithm (bits addressBits Memory State Program run WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Spec (Basis cvpBits)
open GramScale (columns rhs)
open Edge (ExactRun RowAt TableAt)

variable {f m n p q i w : ℕ} {B : Basis m n} {t : Fin m → ℚ} {s u v : Memory}
variable {W : Window}

theorem advance_exact (lay : CacheRAM.Layout W (residual f m n) f (chart f m n) m n)
    (count : u 216 = (n : ℤ)) (ptr : u 230 = (chart f m n : ℤ)) :
    ∃ v, ExactRun W (block advanceOps) u v 6 {20,21,212} ∧ v 212 = (finish f m n : ℤ) := by
  have room := lay.room
  have top := lay.top
  have low := lay.low
  unfold CacheRAM.cells at top
  have wn : addressBits n ≤ (W.env 0).width := address_word lay.count
  have wa : bits (u 230) ≤ (W.env 0).width := by rw [ptr]; exact address_word (by omega)
  have w3 : bits (3 : ℤ) ≤ (W.env 0).width := address_word (i := 3) (by omega)
  have w1 : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have plus : bits ((n : ℤ)+3) ≤ (W.env 0).width := by
    exact_mod_cast address_word (w := W) (i := n+3) (by omega)
  have bd : n*(n+3)+1 ≤ W.hi := by rw [Nat.mul_add, Nat.mul_comm n 3]; omega
  have prod : bits ((n : ℤ)*(n+3)) ≤ (W.env 0).width := by
    simpa using address_word (w := W) (i := n*(n+3)) (by omega)
  have inc : bits ((n : ℤ)*(n+3)+1) ≤ (W.env 0).width := by
    simpa using address_word bd
  have safe : safeBlock W advanceOps u := by
    simp [advanceOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, count, wa, wn, inc, plus, prod, w3, w1]
    omega
  have wr : writesIn {20,21,212} advanceOps u := by
    simp [advanceOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  change _ = ((chart f m n + CacheRAM.cells n : ℕ) : ℤ)
  simp [advanceOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, count, ptr,
    CacheRAM.cells]
  ring

structure Returned (f m n : ℕ) (s v : Memory) : Prop where
  cols : v 226 = (f : ℤ)
  cachePtr : v 227 = (chart f m n : ℤ)
  cursor : v 212 = (finish f m n : ℤ)
  scale : v 220 = s 220
  moves : v 224 = s 224
  height : v 231 = s 231

theorem return_exact (h : Input p q f B t s)
    (lay : CacheRAM.Layout W (residual f m n) f (chart f m n) m n)
    (wide : width B t s ≤ (W.env 0).width)
    (saved : Saved f s u) (ptr : u 230 = (chart f m n : ℤ)) (den : u 231 = s 220)
    (next : u 212 = (finish f m n : ℤ)) :
    ∃ v, ExactRun W (block returnOps) u v 6 closeWrites ∧ Returned f m n s v := by
  have room := lay.room
  have top := lay.top
  have stop := lay.qEnd
  have wf : bits (u 200) ≤ (W.env 0).width := by rw [saved.cols]; exact address_word (by omega)
  have wa : bits (u 230) ≤ (W.env 0).width := by rw [ptr]; exact address_word (by omega)
  unfold width at wide
  have wo : bits (u 202) ≤ (W.env 0).width := by rw [saved.moves]; omega
  have wh : bits (u 203) ≤ (W.env 0).width := by rw [saved.height]; omega
  have we : bits (u 231) ≤ (W.env 0).width := by
    rw [den, h.scale]; exact (CacheRAM.wire_den B t).2.trans (by omega)
  have safe : safeBlock W returnOps u := by
    simp [returnOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, wa, wf, we, wo, wh]
    omega
  have wr : writesIn closeWrites returnOps u := by
    simp [returnOps, writesIn, Named.Op.lower, writeAddress, closeWrites]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  constructor <;> simp [returnOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    next, saved.cols, saved.moves, saved.height, ptr, den]

theorem close_exact (h : Input p q f B t s) (hw : width B t s ≤ w)
    (saved : Saved f s u)
    (done : CacheRAM.Complete (residual f m n) f (chart f m n) (Twice.inputDen B t)
      (columns B t) (rhs B t) u) :
    ∃ v, ExactRun (window f m n w) close u v 12 closeWrites ∧ Returned f m n s v := by
  have lay := layout h.high m n w
  obtain ⟨a, advance, next⟩ := advance_exact lay done.count done.base
  have saved' : Saved f s a :=
    ⟨(advance.frame _ (by decide)).trans saved.cols,
      (advance.frame _ (by decide)).trans saved.moves,
      (advance.frame _ (by decide)).trans saved.height⟩
  obtain ⟨v, last, regs⟩ := return_exact h lay (hw.trans (spare ..)) saved'
    ((advance.frame _ (by decide)).trans done.base)
    ((advance.frame _ (by decide)).trans (done.origD.trans h.scale.symm)) next
  exact ⟨v, (advance.enlarge (by decide : ({20,21,212} : Finset ℕ) ⊆ closeWrites)).seq last, regs⟩

/-- The exact chart, indexed by the original free address. Both the
initial columns and the last cut of the integer Gram process remain in RAM. -/
structure Chart (f : ℕ) (B : Basis m n) (t : Fin m → ℚ) (v : Memory) : Prop where
  packed : GramRAM.Packed v f (columns B t) (rhs B t)
  gram : GramRAM.Packed v (residual f m n) (GramScale.tab B t n).cols (GramScale.tab B t n).target
  cache : CacheRAM.Materialized (chart f m n) (LevelReuse.prepare B t) v
  canonical : v (CacheRAM.denominator (chart f m n) n) = (Twice.inputDen B t : ℤ)
  cut : v 214 = (GramScale.tab B t n).denom
  last : v 38 = v 214

theorem Chart.of_close (hf : 265 ≤ f)
    (done : CacheRAM.Complete (residual f m n) f (chart f m n) (Twice.inputDen B t)
      (columns B t) (rhs B t) u) (fr : SameOutside closeWrites u v) :
    Chart f B t v := by
  have hp : f ≤ residual f m n := Nat.le_add_right ..
  have ha : residual f m n ≤ chart f m n := Nat.le_add_right ..
  have high (i : ℕ) (hi : f ≤ i) : v i = u i :=
    fr i (by simp [closeWrites]; omega)
  have cache : CacheRAM.Materialized (chart f m n) (LevelReuse.prepare B t) v :=
    WarmClear.Caches.keep_cache done.cache (fun i hi _ => high i (by omega))
  exact ⟨fun j hj i => (high _ (by omega)).trans (done.xs j hj i),
    fun j hj i => (high _ (by omega)).trans (done.ys j hj i), cache, cache.den,
    (fr 214 (by decide)).trans done.gramDen,
    (fr 38 (by decide)).trans (done.agree.trans (fr 214 (by decide)).symm)⟩

#print axioms advance_exact
#print axioms return_exact
#print axioms close_exact
#print axioms Chart.of_close
end CVPRelease.ColdCache
