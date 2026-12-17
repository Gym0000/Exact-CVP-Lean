import ExactCVP.ReleaseCacheRAMTrace

/-! # Every output slot receives a real store, even for a zero result -/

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

open Edge (Log loopLog)
open Chunks (Access indirect Follows)
open LinftySVP.Algorithm (run)

theorem loop_member {f : Fin n → Log} {x : Option Access} (i : Fin n)
    (mem : x ∈ f i) (l : ℕ) (hl : l ≤ n) (lt : i.val < l) : x ∈ loopLog f l hl := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [loopLog,List.mem_append,List.mem_append,List.mem_append]
    by_cases eq : i.val = l
    · exact .inr (.inl ((show i = ⟨l,hl⟩ from Fin.ext eq) ▸ mem))
    · exact .inr (.inr (.inr (ih (by omega) (by omega))))

theorem forward_member {f : Fin n → Log} {x : Option Access} (i : Fin n)
    (mem : x ∈ f i) : x ∈ loopLog (fun l => f (forward l)) n le_rfl := by
  have inv : forward (forward i) = i := by
    apply Fin.ext
    simp only [forward]
    omega
  apply loop_member (forward i) _ n le_rfl (forward i).isLt
  rw [inv]
  exact mem

theorem row_member {x : Option Access} (i : Fin n) (mem : x ∈ rowLog p q a X y S i) :
    x ∈ accessLog p q a D X y S :=
  List.mem_append_right _ (forward_member (f := rowLog p q a X y S) i mem)

theorem entry_store (p q a : ℕ) (D : ℤ) (X : Data m n) (y : Column m) (S : Table m n)
    (i j : Fin n) :
    some (.write (a+i.val*n+j.val) (dot (S.cols i) (X j))) ∈ accessLog p q a D X y S := by
  apply row_member i
  rw [rowLog,List.mem_append,lineLog,List.mem_append,List.mem_append]
  refine .inl (.inr (.inl (forward_member (f := pairLog p q a X S i) j ?_)))
  simp [pairLog]

/-- The log covers the final contents of the entire contiguous allocation. -/
theorem store_coverage (p q : ℕ) (h : Materialized a (LevelReuse.extract D X y S) u)
    (l : ℕ) (hl : l ∈ rg a (cells n)) :
    some (.write l (u l)) ∈ accessLog p q a D X y S := by
  rw [mem_rg,← end_eq] at hl
  by_cases mat : l < targets a n
  · let off : Fin (n*n) := ⟨l-a,by unfold targets at mat; omega⟩
    have eq : l = a+off.divNat.val*n+off.modNat.val := by
      rw [Nat.add_assoc,Edge.flat_index]
      dsimp [off]
      omega
    rw [eq,h.entries]
    exact entry_store ..
  by_cases tgt : l < diagonals a n
  · let i : Fin n := ⟨l-targets a n,by unfold diagonals at tgt; omega⟩
    have eq : l = targets a n+i.val := by dsimp [i]; omega
    rw [eq,h.target]
    apply row_member i
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_self ..))
  by_cases dg : l < predecessors a n
  · let i : Fin n := ⟨l-diagonals a n,by unfold predecessors at dg; omega⟩
    have eq : l = diagonals a n+i.val := by dsimp [i]; omega
    rw [eq,h.diag]
    apply row_member i
    rw [rowLog,List.mem_append,List.mem_append]
    exact .inr (.inl (by simp [closeLog,LevelReuse.extract]))
  by_cases pred : l < denominator a n
  · let i : Fin n := ⟨l-predecessors a n,by unfold denominator at pred; omega⟩
    have eq : l = predecessors a n+i.val := by dsimp [i]; omega
    rw [eq,h.prev]
    apply row_member i
    rw [rowLog,List.mem_append,List.mem_append]
    exact .inr (.inl (by simp [closeLog,LevelReuse.extract]))
  have eq : l = denominator a n := by omega
  rw [eq,h.den]
  apply List.mem_append_left
  simp [initLog,LevelReuse.extract]

/-- The same tick works in all supported states. The operation observed is an
indirect write of the returned word, regardless of the old contents. -/
def Stores (P : Program) (z : State) (steps a n : ℕ) (u : Memory) : Prop :=
  ∀ l ∈ rg a (cells n), ∃ j < steps, ∀ v ∈ (run P j z).support,
    indirect v.mem P[v.pc]? = some (.write l (u l))

theorem follows_stores {P : Program} {z : State} (h : Materialized a (LevelReuse.extract D X y S) u)
    (trace : Follows P z (accessLog p q a D X y S)) : Stores P z (ticks m n) a n u := by
  intro l hl
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp (store_coverage p q h l hl)
  exact ⟨j,by rwa [accessLog_length] at hj,fun v hv => (trace j hj v hv).trans eq⟩

#print axioms entry_store
#print axioms store_coverage
#print axioms follows_stores
end CVPRelease.CacheRAM
