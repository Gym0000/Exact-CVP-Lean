import ExactCVP.ReleaseCacheRAMInit

/-! # Completing the whole cache, with exact charged execution -/

namespace CVPRelease.CacheRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column Table dot basis)
open GramRAM (Packed Small DotInput DotLayout GramLayout dotText dotTicks dotWrites
  dotWidth dot_bits dot_fits dot_exact mem_dotWrites Placed code)
open Edge (ExactRun RowAt Fits)

variable {W : Window} {s u : Memory} {p q a m n w k : ℕ} {D : ℤ}
  {X : Data m n} {y : Column m} {S : Table m n}

theorem Outer.control (h : Outer p q a D X y S k s) (lay : Layout W p q a m n) :
    Outer p q a D X y S k (s.update ctl 1) := by
  have ctrl : ctl ∈ writes a n := Finset.mem_union_left _ (mem_bank.mpr (by decide))
  have fr := (SameOutside.refl _ s).update ctrl 1
  have low := lay.low
  have keep : ∀ x : ℕ, x ≠ 256 → (s.update ctl 1) x = s x :=
    fun x hx => by simp [show ctl = 256 from rfl,Finsupp.update_apply,hx]
  refine ⟨h.data.keep lay fr (keep 30 (by decide)) (keep 32 (by decide)),
    h.ptr.keep (fun _ _ => keep _ (by omega)),(keep 33 (by decide)).trans h.dst,
    (keep 38 (by decide)).trans h.scale,
    (keep _ (by unfold denominator predecessors diagonals targets; omega)).trans h.den,?_⟩
  intro i hi
  have row := h.rows i hi
  exact ⟨fun j => (keep _ (by omega)).trans (row.entries j),
    (keep _ (by unfold targets; omega)).trans row.target,
    (keep _ (by unfold diagonals targets; omega)).trans row.diag,
    (keep _ (by unfold predecessors diagonals targets; omega)).trans row.prev⟩

theorem Outer.step (h : Outer p q a D X y S (k+1) s) (lay : Layout W p q a m n)
    (size : Size W w D X y S) (hk : k < n) :
    ∃ u, ExactRun W rowText s u (rowTicks m n) (writes a n) ∧ Outer p q a D X y S k u := by
  let i : Fin n := ⟨n-(k+1),by omega⟩
  have next : i.val + 1 = n-k := by dsimp [i]; omega
  obtain ⟨u,path,row,ptr,dst,prev⟩ := row_exact lay h.data size i hk h.ptr h.dst h.scale
  have held := fun {x : ℕ} => row_low (x := x) lay.low i path.frame
  have run := path.enlarge (row_sub a i)
  refine ⟨u,run,h.data.keep lay run.frame (held (.inl rfl)) (held (.inr (.inl rfl))),
    next ▸ ptr,?_,prev.trans (scale_congr next),(held (.inr (.inr rfl))).trans h.den,?_⟩
  · rw [← next]
    exact dst
  intro j hj
  rw [← next] at hj
  by_cases eq : j = i
  · subst j
    exact row
  have ne : j.val ≠ i.val := fun e => eq (Fin.ext e)
  have lt : j.val < i.val := by omega
  exact (h.rows j lt).keep lay.low lt path.frame

/-- Every word is specified, including the redundant diagonal and the input denominator. -/
structure Materialized (a : ℕ) (C : LevelReuse.Cache n) (s : Memory) : Prop where
  entries : ∀ i j : Fin n, s (a+i.val*n+j.val) = C.entries i j
  target : ∀ i : Fin n, s (targets a n+i.val) = C.target i
  diag : ∀ i : Fin n, s (diagonals a n+i.val) = C.entries i i
  prev : ∀ i : Fin n, s (predecessors a n+i.val) = C.before i
  den : s (denominator a n) = C.denominator
  positive : 0 < C.denominator

structure Built (p q a : ℕ) (D : ℤ) (X : Data m n) (y : Column m) (S : Table m n)
    (u : Memory) : Prop where
  cache : Materialized a (LevelReuse.extract D X y S) u
  xs : Packed u q X y
  ys : Packed u p S.cols S.target
  finalScale : u 38 = GramInteger.scale X S n le_rfl
  base : u 230 = (a : ℤ)
  origD : u 231 = D
  count : u 216 = (n : ℤ)
  control : u ctl = 1

theorem cache_exact (lay : Layout W p q a m n) (input : Input p q a D X y S s)
    (size : Size W w D X y S) :
    ∃ u, ExactRun W text s u (ticks m n) (writes a n) ∧ Built p q a D X y S u := by
  obtain ⟨v,start,init⟩ := init_exact lay input size.den
  have ctrl : ctl ∈ writes a n := Finset.mem_union_left _ (mem_bank.mpr (by decide))
  obtain ⟨u,loop,out,last⟩ := ExactRun.countdown (r := r[31]) (b := rowText)
    (ticks := rowTicks m n) (I := Outer p q a D X y S) lay.room ctrl lay.count
    (fun _ _ h => h.ptr.count) (fun _ _ h => h.control lay)
    (fun _ _ hk h => h.step lay size hk) init
  have path := start.seq loop
  have rows := fun i : Fin n => out.rows i i.isLt
  have low := lay.low
  refine ⟨u,path,⟨fun i => (rows i).entries,fun i => (rows i).target,fun i => (rows i).diag,
    fun i => (rows i).prev,out.den,size.positive⟩,out.data.xs,out.data.ys,out.scale,
    (path.frame 230 ?_).trans input.dest,(path.frame 231 ?_).trans input.den,out.data.count,last⟩ <;>
    rw [writes,Finset.mem_union,mem_bank,mem_rg] <;> omega

theorem cache_runs (lay : Layout W p q a m n) (input : Input p q a D X y S s)
    (size : Size W w D X y S) :
    Runs W text s (ticks m n) (writes a n) (Built p q a D X y S) := by
  obtain ⟨_,path,post⟩ := cache_exact lay input size
  exact path.runs post

/-- No supplied pivot, prefix determinant or scale word is required. -/
theorem runs (lay : Layout W p q a m n) (input : Input p q a D X y (GramCore.run X y n) s)
    (ind : LinearIndependent ℚ (basis X).col) (small : Small w X y)
    (pos : 0 < D) (den : bits D ≤ (W.env 0).width)
    (wide : 2*GramActual.field m n w ≤ W.width) :
    Runs W text s (ticks m n) (writes a n) (Built p q a D X y (GramCore.run X y n)) :=
  cache_runs lay input (uniform ind small pos den wide)

#print axioms cache_exact
#print axioms cache_runs
#print axioms runs
end CVPRelease.CacheRAM
