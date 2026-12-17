import ExactCVP.ReleaseDigitRAMBody

/-!
# The returning countdown and its physical array

At remaining count k, the first n-k words have already been stored. The
invariant makes no assertion about any later word or the old control cell.
-/

namespace CVPRelease.DigitRAM

open LinftySVP.Algorithm (bits Memory)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Log RowAt Observed loopLog)
open ScoreRAM (Traced)
open Tiny (leafCount)
open Backsolve (digits)

variable {W : Window} {out n a k : ℕ} {m : Memory}

def accessLog (out n a : ℕ) : Log :=
  List.replicate 7 none ++ loopLog (fun i : Fin n => bodyLog out a i.rev) n le_rfl

theorem log_length (out n a : ℕ) : (accessLog out n a).length = ticks n := by
  rw [accessLog, List.length_append, Edge.loopLog_length (ticks := 12) (fun _ => rfl)]
  rfl

structure Filling (out n a k : ℕ) (m : Memory) : Prop where
  args : Args out n a m
  live : Live k (out+(n-k)) (n-k) m
  filled : ∀ i : Fin n, i.val < n-k → m (out+i.val) = digits n a i

theorem Filling.control (inv : Filling out n a k m) (lay : Layout W out n a) :
    Filling out n a k (m.update ctl 1) := by
  have ctrl : ctl ∈ fixed := mem_fixed.mpr (.inr (.inr rfl))
  have fr := (SameOutside.refl fixed m).update ctrl 1
  refine ⟨inv.args.keep lay.apart (fr.mono Finset.subset_union_left), ?_,
    fun i hi => (fr _ (lay.slot i).2).trans (inv.filled i hi)⟩
  have h := inv.live
  constructor <;> simp [show ctl = 256 from rfl, Finsupp.update_apply, h.one, h.left,
    h.radius, h.ptr, h.multiplier, h.three, h.denom]

theorem Filling.step (j : Fin n) (lay : Layout W out n a) (inv : Filling out n a (j.val+1) m) :
    ∃ u, Traced W body m u 12 (writes out n) (bodyLog out a j.rev) ∧
      Filling out n a j.val u := by
  have pos : j.rev.val = n-(j.val+1) := by simp [Fin.rev]
  have next : j.rev.val+1 = n-j.val := by omega
  have h := inv.live
  rw [← pos] at h
  obtain ⟨u, cell, live, written⟩ := body_exact j.rev lay j.isLt h inv.args.ordinal
  have sub : insert (out+j.rev.val) fixed ⊆ writes out n := by
    apply Finset.insert_subset
    · exact Finset.mem_union_right _ (mem_rg.mpr
        ⟨Nat.le_add_right .., Nat.add_lt_add_left j.rev.isLt out⟩)
    · exact Finset.subset_union_left
  have path := cell.enlarge sub
  rw [next] at live
  refine ⟨u, path, inv.args.keep lay.apart path.frame, live, ?_⟩
  intro i hi
  by_cases same : i = j.rev
  · subst i
    exact written
  have ne : i.val ≠ j.rev.val := fun e => same (Fin.ext e)
  have free : out+i.val ∉ insert (out+j.rev.val) fixed := by
    rw [Finset.mem_insert]
    exact not_or.mpr ⟨by omega, (lay.slot i).2⟩
  exact (cell.frame _ free).trans (inv.filled i (by omega))

/-- Return values include the three unchanged inputs, one-past cursor,
the exact count, and a contiguous signed vector in increasing index order. -/
structure Output (out n a : ℕ) (m : Memory) : Prop where
  args : Args out n a m
  values : RowAt m out (digits n a)
  count : m 220 = (leafCount n : ℤ)
  countBits : bits (m 220) ≤ MixedRadix.codeBits n
  digitBits : ∀ i : Fin n, bits (m (out+i.val)) ≤ i.val/2 + 1
  endpoints : Live 0 (out+n) n m
  control : m ctl = 1

/-- Exact fuel and access log, independent of the placement, for all ordinals. -/
theorem exact_run (lay : Layout W out n a) (args : Args out n a m) :
    ∃ u, Traced W text m u (ticks n) (writes out n) (accessLog out n a) ∧
      Output out n a u := by
  obtain ⟨x, first, live⟩ := init_exact lay args
  have init := first.enlarge (show fixed ⊆ writes out n from Finset.subset_union_left)
  have start : Filling out n a n x := by
    refine ⟨args.keep lay.apart init.frame, ?_, fun i hi => by omega⟩
    simpa using live
  have ctrl : ctl ∈ writes out n := mem_writes.mpr (.inl (.inr (.inr rfl)))
  obtain ⟨u, loop, done, control⟩ := Traced.countdown (reg := 21) (b := body)
    (I := Filling out n a) (k := 12) (f := fun i : Fin n => bodyLog out a i.rev)
    lay.room ctrl lay.rank (fun _ => rfl) (fun _ _ inv => inv.live.left)
    (fun _ _ inv => inv.control lay) (fun j _ inv => inv.step j lay) start
  have row : RowAt u out (digits n a) := fun i => done.filled i i.isLt
  have last : Live 0 (out+n) n u := done.live
  refine ⟨u, init.seq loop, done.args, row, last.denom, ?_, ?_, last, control⟩
  · rw [last.denom]
    exact count_bits le_rfl
  · intro i
    rw [row i]
    exact digit_bits a i

/-- Composable RSA RAM contract. -/
theorem runs (lay : Layout W out n a) (args : Args out n a m) :
    Runs W text m (ticks n) (writes out n) (Output out n a) := by
  obtain ⟨_, path, result⟩ := exact_run lay args
  exact path.runs result

theorem contract (lay : Layout W out n a) (args : Args out n a m) :
    Runs W text m (ticks n) (writes out n)
      (fun u => Output out n a u ∧ SameOutside (writes out n) m u) ∧
    PrefixIn text m (ticks n) (writes out n) ∧ Observed text m (accessLog out n a) := by
  obtain ⟨_, path, result⟩ := exact_run lay args
  exact ⟨path.runs ⟨result, path.frame⟩, path.writes, path.accesses⟩

#print axioms exact_run
#print axioms runs
#print axioms contract

end CVPRelease.DigitRAM
