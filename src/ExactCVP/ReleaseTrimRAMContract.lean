import ExactCVP.ReleaseTrimRAMMemory
import ExactCVP.ReleaseTrimRAMSchedule

/-! A single witness for the mathematical result, the compositional run,
and the execution in every surrounding program. -/
namespace CVPRelease.TrimRAM
open LinftySVP.Algorithm.Structured (SameOutside Op)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun)
open Split (IntTable)
open LinftySVP.Algorithm (Memory bits addressBits Program State run bits_add_bound bits_mul_bound bits_sub_bound)
open Edge (Observed Log loopLog loopLog_length)
open Chunks (Access Follows indirect blockLog)
open LinftySVP.Algorithm.Structured (At fragment)
open RSA.Machine.Primitives

open Spec (Basis Coeff)
open Edge (rowView)
open ScoreRAM (stores)
variable {W : Window} {s y : Memory} {c : Params} {u w k : ℕ} {f : Fin u → ℤ}
variable {src dst n : ℕ} {Z : IntTable u n} {is : List (Fin u)}

variable {p : ℕ} {A : Basis p n} {t : Fin p → ℚ} {margin : ℚ}
  {xs : List (Coeff n)} {g : Fin xs.length → ℤ}

theorem Represents.raw_length (rep : Represents c A t margin xs g) :
    (survivors c g).length = (CleanList.trim A t margin xs).length := by
  rw [← rep.trim_eq, List.length_map]

theorem Result.measured (out : Result c src dst A t margin xs g y)
    (rep : Represents c A t margin xs g) :
    y 22 = ((2^(c.a+18*c.d) : ℕ) : ℤ) ∧
    y 46 + y 22 = ((CleanList.trim A t margin xs).length : ℤ) ∧
    (0 < y 46 ↔ 2^(c.a+18*c.d) < (CleanList.trim A t margin xs).length) := by
  have index := out.physical.index
  rw [index.diff, index.ready.cap, rep.raw_length, Params.exp]
  omega

/-- All three count regimes, including equality with the cutoff. -/
theorem Result.cutoff (out : Result c src dst A t margin xs g y)
    (rep : Represents c A t margin xs g) :
    (0 < y 46 → y 41 = 0 ∧ readIDs y = [] ∧ readRows n y = []) ∧
    (y 46 ≤ 0 → y 41 = y 46 + y 22 ∧ readRows n y = CleanList.trim A t margin xs) := by
  obtain ⟨_, count, cut⟩ := out.measured rep
  constructor
  · intro pos
    have ov : 2^c.exp < (survivors c g).length := rep.raw_length.symm ▸ cut.mp pos
    have eq : selected c g = [] := ite_eq_right (not_le.mpr ov)
    rw [out.physical.index.count, out.physical.ids, out.physical.rows, eq]
    simp
  · intro ok
    have le := le_of_not_gt (mt cut.mpr (not_lt.mpr ok))
    change (CleanList.trim A t margin xs).length ≤ Nat.pow 2 (c.a+18*c.d) at le
    rw [out.length, out.read, CleanList.checked, ite_eq_left le, count]
    exact ⟨rfl, rfl⟩

/-- A checked result and a unique chosen output memory shared by every
caller placement. No data other than the ABI and the two read-only tables
are required at entry. -/
structure Certificate (c : Params) (src dst w : ℕ) (A : Basis p n) (t : Fin p → ℚ)
    (margin : ℚ) (xs : List (Coeff n)) (g : Fin xs.length → ℤ) (s y : Memory) : Prop where
  result : Result c src dst A t margin xs g y
  path : ExactRun (window c src dst xs.length n w) trimText s y (ticks c g n) (footprint c g dst n)
  runs : Runs (window c src dst xs.length n w) trimText s (ticks c g n) (footprint c g dst n)
    (fun m => m = y ∧ Result c src dst A t margin xs g m ∧ SameOutside (footprint c g dst n) s m)
  accesses : Observed trimText s (trimLog c src dst g xs.get)
  length : (trimLog c src dst g xs.get).length = ticks c g n
  order : stores (trimLog c src dst g xs.get) =
    idStores c (survivors c g) ++ rowStores dst xs.get (selected c g)
  placed : ∀ (P : Program) (a : State), a.mem = s → a.halted = false →
    At P a.pc (trimProgram a.pc) → ∃ b, b.mem = y ∧ Returned c src dst n w g P a b ∧
      Follows P a (trimLog c src dst g xs.get)

/-- The exact read and return theorem for the fixed text. In particular
the returned memory and exact tick count are independent of placement. -/
theorem trim_correct (l : Separated c src dst xs.length n) (h : Input c g s)
    (fit : Bounds c g w) (rows : Rows src dst xs.get s) (values : FitsTable w xs.get)
    (rep : Represents c A t margin xs g) :
    ∃ y, Certificate c src dst w A t margin xs g s y := by
  obtain ⟨y, path, out⟩ := trim_exact (l.layout w) h fit rows values
  have exactRows := out.result rep
  have log := trim_accesses (l.layout w) h fit rows values
  refine ⟨y, exactRows, path, path.runs ⟨rfl, exactRows, path.frame⟩,
    log, trimLog_length .., trim_stores .., ?_⟩
  intro P a mem live code
  subst s
  obtain ⟨b, pc, running, same, span, time, wr, fr⟩ :=
    path.placed (post := fun m => m = y) rfl P a rfl live code (a.pc+83) le_rfl
  obtain ⟨width, price⟩ := price_bound c src dst xs.length n w a.pc
  have rate := tick_bound c g n
  exact ⟨b, same, ⟨span.run, pc, running, rate, span.prefix.mono le_rfl width,
    time.trans (Nat.add_le_add_left (Nat.mul_le_mul price rate) _), wr, fr⟩,
    log P a rfl live code⟩

/-- Physical inputs alone determine the score function and sufficient width.
No best value, cutoff, index or scratch-word bound appears in the premises. -/
theorem release (l : Separated c src dst xs.length n) (h : Args c src dst xs.length n s)
    (rows : TableAt s src xs.get) (rep : Represents c A t margin xs (rowView s c.scores xs.length)) :
    ∃ y, Certificate c src dst (dataWidth c src xs.length n s) A t margin xs
      (rowView s c.scores xs.length) s y := by
  obtain ⟨fit, vals⟩ := data_fits c src xs.length n s
  have eq : Edge.tableView s src xs.length n = xs.get := funext fun i => funext (rows i)
  rw [eq] at vals
  exact trim_correct l ⟨⟨h.count, h.scores, fun _ => rfl⟩, h.a, h.d, h.e, h.b, h.q, h.ids⟩
    fit ⟨h.stride, h.src, h.dst, rows⟩ vals rep

#print axioms release
#print axioms Result.cutoff
end CVPRelease.TrimRAM
