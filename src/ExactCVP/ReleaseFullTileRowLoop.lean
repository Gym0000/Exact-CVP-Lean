import ExactCVP.ReleaseFullTileRow

/-! # Row invariant and exact physical copy -/
namespace CVPRelease.FullTile

open CVP.BlockSearch
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt FitsTable RowAt)
open Split (IntTable)


variable {W : Window} {m : Memory} {p q d r s n : ℕ} {x : Fin d → ℤ}

structure Copying (p q : ℕ) (x : Fin d → ℤ) (n : ℕ) (m : Memory) : Prop where
  args : RowRegs p q n m
  source : RowAt m p x
  copied : ∀ i : Fin d, n ≤ i.val → m (q+i.val) = x i

theorem Copying.control (h : Copying p q x n m) (hp : 256 < p) (hq : 256 < q) :
    Copying p q x n (m.update ctl 1) := by
  have eq : ctl = 256 := rfl
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> simp [eq, Finsupp.update_apply, h.args.one, h.args.count, h.args.src, h.args.dst]
  · intro i
    simp [eq, Finsupp.update_apply, show p+i.val ≠ 256 by omega, h.source i]
  · intro i hi
    simp [eq, Finsupp.update_apply, show q+i.val ≠ 256 by omega, h.copied i hi]

theorem Copying.step (hp : 256 < p) (sep : p+d ≤ q) (endQ : q+d ≤ W.hi)
    (wide : Edge.Fits (W.env 0).width x) (hn : n < d) (h : Copying p q x (n+1) m) :
    ∃ u, ExactRun W (block transferOps) m u 5 (rowWrites q d) ∧ Copying p q x n u := by
  let k : Fin d := ⟨n,hn⟩
  obtain ⟨u,path,args,stored⟩ := transfer_exact hp (by omega) (by omega) (by omega)
    h.args (h.source k) (wide k)
  have sub : insert (q+n) (rg 24 6) ⊆ rowWrites q d := by
    intro a ha
    rw [Finset.mem_insert, mem_rg] at ha
    rw [mem_rowWrites]
    omega
  refine ⟨u,path.enlarge sub,args,?_,?_⟩
  · intro i
    exact (path.frame _ (by rw [Finset.mem_insert, mem_rg]; omega)).trans (h.source i)
  · intro i hi
    by_cases he : i = k
    · subst i
      exact stored
    · have hn' : i.val ≠ n := fun e => he (Fin.ext e)
      exact (path.frame _ (by rw [Finset.mem_insert, mem_rg]; omega)).trans (h.copied i (by omega))

/-- The coordinate loop uses no division and performs no indirect access
when the row has zero width. -/
theorem row_exact (hp : 256 < p) (hr : r ≤ W.hi) (hs : s ≤ W.hi)
    (sep : p+r*d+d ≤ q) (endQ : q+s*d+d ≤ W.hi)
    (one : m 20 = 1) (ri : m 22 = (r : ℤ)) (si : m 23 = (s : ℤ))
    (src : m 200 = (p : ℤ)) (dim : m 205 = (d : ℤ)) (dst : m 201 = (q : ℤ))
    (input : RowAt m (p+r*d) x) (wide : Edge.Fits (W.env 0).width x) :
    ∃ u, ExactRun W rowText m u (rowTicks d) (rowWrites (q+s*d) d) ∧
      RowAt u (q+s*d) x := by
  obtain ⟨v,init,args⟩ := address_exact (by omega) hr hs (by omega) endQ one ri si src dim dst
  have first : Copying (p+r*d) (q+s*d) x d v := by
    refine ⟨args, fun i => (init.frame _ (by rw [mem_rg]; omega)).trans (input i), ?_⟩
    intro i hi
    omega
  obtain ⟨u,loop,done,_⟩ := ExactRun.countdown (r := 26) (b := block transferOps)
    (I := Copying (p+r*d) (q+s*d) x) (E := rowWrites (q+s*d) d) (ticks := 5) (W := W)
    (by change 256 < _; omega) (by rw [mem_rowWrites]; exact .inl (.inr rfl)) (by omega)
    (fun _ _ inv => inv.args.count) (fun _ _ inv => inv.control (by omega) (by omega))
    (fun _ _ hn inv => Copying.step (by omega) (by omega) endQ wide hn inv) first
  have sub : rg 24 6 ⊆ rowWrites (q+s*d) d :=
    fun _ h => mem_rowWrites.mpr (.inl (.inl (mem_rg.mp h)))
  exact ⟨u,(init.enlarge sub).seq loop,fun i => done.copied i (Nat.zero_le _)⟩

#print axioms row_exact

end CVPRelease.FullTile
