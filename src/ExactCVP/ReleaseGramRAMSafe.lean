import ExactCVP.ReleaseGramRAMAccess

/-! # Effective addresses and words in the caller program -/

namespace CVPRelease.GramRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Column dot blend project)
open Edge (ExactRun Fits RowAt)
open LinftySVP.Algorithm renaming bits → ramBits, addressBits → addrBits, Memory → Mem,
  Program → Prog, State → RamState, run → ramRun
open Chunks (Access Follows indirect blockLog)
open Edge (Log Observed loopLog loopLog_length)

variable {W : Window} {s u : Mem} {p q r m w k : ℕ} {v x y : Column m} {d e l : ℤ}

/-- Reads use the entry words, even though one of the three arrays is
overwritten. Stores carry the final projected word for their index. -/
def Allowed (W : Window) (s : Mem) (p q r w : ℕ) (d e : ℤ) (v x y : Column m) :
    Option Access → Prop
  | none => True
  | some (.read a z) =>
      257 < a ∧ a < W.hi ∧ (a ∈ rg p m ∨ a ∈ rg q m ∨ a ∈ rg r m) ∧
        s a = z ∧ ramBits z ≤ w
  | some (.write a z) =>
      257 < a ∧ a < W.hi ∧ a ∉ rg p m ∧ a ∉ rg q m ∧ ramBits z ≤ projectWidth w m ∧
        ∃ i : Fin m, a = r+i.val ∧ z = project d e v x y i

theorem log_allowed (lay : Layout W p q r m) (input : Input p q r d e v x y s)
    (he : ramBits e ≤ dotWidth w m) (hv : Fits w v) (hx : Fits w x) (hy : Fits w y) :
    ∀ a ∈ projectLog p q r d e v x y, Allowed W s p q r w d e v x y a := by
  have no : Allowed W s p q r w d e v x y none := trivial
  have inside (b : ℕ) (i : Fin m) : b+i.val ∈ rg b m :=
    mem_rg.mpr ⟨Nat.le_add_right .., by omega⟩
  have pivot (i : Fin m) : Allowed W s p q r w d e v x y (some (.read (p+i.val) (v i))) :=
    ⟨lay.pLow.trans_le (Nat.le_add_right ..), (lay.rows.addresses i).1.2,
      .inl (inside _ _), input.vs i, hv i⟩
  rw [projectLog, List.forall_mem_append, dotLog, List.forall_mem_append,
    blendLog, List.forall_mem_append]
  refine ⟨⟨by simp [no], Edge.loopLog_all no ?_ _ _⟩,
    by simp [no], Edge.loopLog_all no ?_ _ _⟩
  · intro i
    have orig : Allowed W s p q r w d e v x y (some (.read (q+i.val) (x i))) :=
      ⟨lay.qLow.trans_le (Nat.le_add_right ..), (lay.toDotLayout.rows.addresses i).2.2,
        .inr (.inl (inside _ _)), input.xs i, hx i⟩
    simp [dotRoundLog, readLog, no, pivot, orig]
  · intro i
    have low := lay.rLow.trans_le (Nat.le_add_right r i.val)
    have high := (lay.rows.addresses i).2.2
    have old : Allowed W s p q r w d e v x y (some (.read (r+i.val) (y i))) :=
      ⟨low, high, .inr (.inr (inside _ _)), input.ys i, hy i⟩
    have put : Allowed W s p q r w d e v x y
        (some (.write (r+i.val) (blend d e (dot v x) (y i) (v i)))) :=
      ⟨low, high, Finset.disjoint_left.mp lay.pivotFree.symm (inside r i),
        Finset.disjoint_left.mp lay.originalFree.symm (inside r i),
        project_bits d he hv hx hy i, i, rfl, rfl⟩
    simp [blendRoundLog, readLog, no, pivot, old, put]

theorem project_indirect_safe {P : Prog} {z : RamState} (lay : Layout W p q r m)
    (input : Input p q r d e v x y z.mem) (hd : ramBits d ≤ w) (he : ramBits e ≤ dotWidth w m)
    (hv : Fits w v) (hx : Fits w x) (hy : Fits w y) (width : 3*w ≤ W.width)
    (live : z.halted = false) (here : At P z.pc (projectProgram z.pc)) :
    ∀ j < projectTicks m, ∀ a ∈ (ramRun P j z).support,
      Allowed W z.mem p q r w d e v x y (indirect a.mem P[a.pc]?) := by
  intro j hj a ha
  have len : j < (projectLog p q r d e v x y).length := by rw [projectLog_length]; exact hj
  rw [project_accesses lay input hd he hv hx hy width P z rfl live here j len a ha]
  exact log_allowed lay input he hv hx hy _ (List.getElem_mem len)

#print axioms project_indirect_safe

end CVPRelease.GramRAM
