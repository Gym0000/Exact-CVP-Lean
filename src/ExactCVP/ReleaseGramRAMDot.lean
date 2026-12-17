import ExactCVP.ReleaseGramRAMArithmetic

/-!
# First pass and diagonal entry

The two reads may alias at any offset. No assumption about 213 through 220
or the contents of the scratch area is needed.
-/

namespace CVPRelease.GramRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Column dot blend project)
open Edge (ExactRun Fits RowAt)
open LinftySVP.Algorithm renaming bits → ramBits, addressBits → addrBits, Memory → Mem,
  Program → Prog, State → RamState, run → ramRun

variable {W : Window} {s u : Mem} {p q r m w k : ℕ} {v x y : Column m} {d e l : ℤ}

structure DotLayout (W : Window) (p q m : ℕ) : Prop where
  pLow : 257 < p
  qLow : 257 < q
  pEnd : p+m ≤ W.hi
  qEnd : q+m ≤ W.hi

theorem DotLayout.rows (h : DotLayout W p q m) : Edge.RowLayout W p q m :=
  ⟨Nat.lt_of_succ_lt h.pLow, Nat.lt_of_succ_lt h.qLow, h.pEnd, h.qEnd⟩

theorem DotLayout.dim (h : DotLayout W p q m) : m ≤ W.hi :=
  (Nat.le_add_left ..).trans h.pEnd

structure DotInput (p q : ℕ) (v x : Column m) (s : Mem) : Prop where
  dim : s 210 = (m : ℤ)
  pivot : s 211 = (p : ℤ)
  original : s 212 = (q : ℤ)
  vs : RowAt s p v
  xs : RowAt s q x

def Kept (s u : Mem) : Prop := ∀ a : ℕ, 210 ≤ a → a ≤ 219 → u a = s a

theorem kept_dot (fr : SameOutside dotWrites s u) : Kept s u :=
  fun a _ _ => fr a (by rw [mem_dotWrites]; omega)

theorem DotInput.keep (h : DotInput p q v x s) (lay : DotLayout W p q m)
    (fr : SameOutside dotWrites s u) : DotInput p q v x u := by
  have hp := lay.pLow
  have hq := lay.qLow
  have keep := kept_dot fr
  exact ⟨(keep 210 le_rfl (by decide)).trans h.dim,
    (keep 211 (by decide) (by decide)).trans h.pivot,
    (keep 212 (by decide) (by decide)).trans h.original,
    fun i => (fr _ (by rw [mem_dotWrites]; omega)).trans (h.vs i),
    fun i => (fr _ (by rw [mem_dotWrites]; omega)).trans (h.xs i)⟩

structure DotInv (p q : ℕ) (v x : Column m) (k : ℕ) (s : Mem) : Prop where
  input : DotInput p q v x s
  counter : Counter s k
  acc : s 220 = tailDot v x k

theorem DotInv.control (h : DotInv p q v x k s) (lay : DotLayout W p q m) :
    DotInv p q v x k (s.update ctl 1) := by
  have ctrl : ctl ∈ dotWrites := mem_dotWrites.mpr (.inr (.inr rfl))
  exact ⟨h.input.keep lay ((SameOutside.refl _ s).update ctrl 1), h.counter.control,
    by simp [show ctl = 256 from rfl, Finsupp.update_apply, h.acc]⟩

theorem DotInv.round (h : DotInv p q v x (k+1) s) (lay : DotLayout W p q m)
    (hv : Fits w v) (hx : Fits w x) (width : dotWidth w m ≤ (W.env 0).width) (hk : k < m) :
    ∃ u, ExactRun W dotBody s u 7 dotWrites ∧ DotInv p q v x k u := by
  let i : Fin m := ⟨k, hk⟩
  have ww := (word_le_dot w m).trans width
  obtain ⟨a, read, regs⟩ := fetch_exact ⟨212, by decide⟩ (by decide) i lay.rows
    h.input.pivot h.input.original h.counter (h.input.vs i) (h.input.xs i)
    ((hv i).trans ww) ((hx i).trans ww)
  have old := (read.frame 220 (by rw [mem_scratch]; omega)).trans h.acc
  obtain ⟨u, add, count, value⟩ := accum_exact lay.rows.room regs old (hv i) (hx i)
    ((tailDot_bits hv hx (k+1)).trans width) ((Nat.le_add_right ..).trans width)
  have path := (read.enlarge scratch_sub).seq add
  refine ⟨u, path, h.input.keep lay path.frame, count, ?_⟩
  rw [show k = i.val from rfl, tailDot_step]
  exact value

structure DotResult (s : Mem) (p q w : ℕ) (v x : Column m) (u : Mem) : Prop where
  input : DotInput p q v x u
  kept : Kept s u
  counter : Counter u 0
  value : u 220 = dot v x
  bound : ramBits (u 220) ≤ dotWidth w m
  control : u ctl = 1

theorem dot_exact (lay : DotLayout W p q m) (input : DotInput p q v x s)
    (hv : Fits w v) (hx : Fits w x) (width : dotWidth w m ≤ (W.env 0).width) :
    ∃ u, ExactRun W dotText s u (dotTicks m) dotWrites ∧ DotResult s p q w v x u := by
  obtain ⟨a, init, counter, zero⟩ := dotInit_exact lay.rows.room lay.dim input.dim
  have start : DotInv p q v x m a :=
    ⟨input.keep lay init.frame, counter, zero.trans (tailDot_empty v x).symm⟩
  have ctrl : ctl ∈ dotWrites := mem_dotWrites.mpr (.inr (.inr rfl))
  obtain ⟨u, path, done, control⟩ := ExactRun.countdown (r := 21) (b := dotBody)
    (I := DotInv p q v x) (ticks := 7) lay.rows.room ctrl lay.dim
    (fun _ _ h => h.counter.count) (fun _ _ h => h.control lay)
    (fun _ _ hk h => h.round lay hv hx width hk) start
  have value := done.acc.trans (tailDot_zero v x)
  exact ⟨u, init.seq path, done.input, kept_dot (init.seq path).frame, done.counter, value,
    value.symm ▸ dot_bits hv hx, control⟩

theorem dot_runs (lay : DotLayout W p q m) (input : DotInput p q v x s)
    (hv : Fits w v) (hx : Fits w x) (width : 2*w ≤ W.width) :
    Runs W dotText s (dotTicks m) dotWrites (DotResult s p q w v x) := by
  obtain ⟨_, path, post⟩ := dot_exact lay input hv hx (dot_fits lay.dim width)
  exact path.runs post

#print axioms dot_runs

/-- The diagonal entry deliberately changes 215. It also leaves 220 available. -/
structure DiagonalResult (s : Mem) (p q w : ℕ) (v x : Column m) (u : Mem) : Prop where
  input : DotInput p q v x u
  kept : ∀ a : ℕ, 210 ≤ a → a ≤ 219 → a ≠ 215 → u a = s a
  scale : u 215 = dot v x
  value : u 220 = dot v x
  bound : ramBits (u 215) ≤ dotWidth w m

theorem diagonal_exact (lay : DotLayout W p q m) (input : DotInput p q v x s)
    (hv : Fits w v) (hx : Fits w x) (width : dotWidth w m ≤ (W.env 0).width) :
    ∃ u, ExactRun W diagonalText s u (diagonalTicks m) diagonalWrites ∧
      DiagonalResult s p q w v x u := by
  obtain ⟨a, path, result⟩ := dot_exact lay input hv hx width
  obtain ⟨u, copy, scale⟩ := handoff_exact lay.rows.room result.counter.one result.value
    ((dot_bits hv hx).trans width)
  have incl : ({215} : Finset ℕ) ⊆ diagonalWrites := by simp [diagonalWrites]
  have full := (path.enlarge (Finset.subset_insert 215 _)).seq (copy.enlarge incl)
  have hp := lay.pLow
  have hq := lay.qLow
  have keep : ∀ i : ℕ, 210 ≤ i → i ≤ 219 → i ≠ 215 → u i = s i := by
    intro i lo hi ne
    apply full.frame
    rw [Finset.mem_insert, mem_dotWrites]
    omega
  refine ⟨u, full, ⟨?_, ?_, ?_, ?_, ?_⟩, keep, scale,
    (copy.frame 220 (by simp)).trans result.value, scale.symm ▸ dot_bits hv hx⟩
  · exact (keep 210 le_rfl (by decide) (by decide)).trans input.dim
  · exact (keep 211 (by decide) (by decide) (by decide)).trans input.pivot
  · exact (keep 212 (by decide) (by decide) (by decide)).trans input.original
  · exact fun i => (copy.frame _ (by simp only [Finset.mem_singleton]; omega)).trans
      (result.input.vs i)
  · exact fun i => (copy.frame _ (by simp only [Finset.mem_singleton]; omega)).trans
      (result.input.xs i)

theorem diagonal_runs (lay : DotLayout W p q m) (input : DotInput p q v x s)
    (hv : Fits w v) (hx : Fits w x) (width : 2*w ≤ W.width) :
    Runs W diagonalText s (diagonalTicks m) diagonalWrites (DiagonalResult s p q w v x) := by
  obtain ⟨_, path, post⟩ := diagonal_exact lay input hv hx (dot_fits lay.dim width)
  exact path.runs post

#print axioms diagonal_runs

end CVPRelease.GramRAM
