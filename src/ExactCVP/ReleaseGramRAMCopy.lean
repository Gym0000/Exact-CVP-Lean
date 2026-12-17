import ExactCVP.ReleaseGramRAMCopyCode

/-! # A descending copy into arbitrary destination memory -/

namespace CVPRelease.GramRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Column dot blend project)
open Edge (ExactRun Fits RowAt)
open LinftySVP.Algorithm renaming bits → ramBits, addressBits → addrBits, Memory → Mem,
  Program → Prog, State → RamState, run → ramRun
open GramCore (Data)
open Edge (TableAt FitsTable)
open GramCore (Table step)

variable {W : Window} {s u : Mem} {p q m n w k : ℕ} {A : Data m n} {t : Column m}
  {T : Table m n}

structure FullInput (p q : ℕ) (A : Data m n) (t : Column m) (s : Mem) : Prop where
  dim : s 210 = (m : ℤ)
  pivot : s 211 = (p : ℤ)
  original : s 212 = (q : ℤ)
  count : s 216 = (n : ℤ)
  xs : Packed s q A t

theorem source_free (lay : GramLayout W p q m n) (hk : k < (n+1)*m) :
    q+k ∉ copyWrites p m n := by
  have hq := lay.qLow
  have away := Finset.disjoint_left.mp lay.sep
    (show q+k ∈ rg q ((n+1)*m) from mem_rg.mpr ⟨Nat.le_add_right .., by omega⟩)
  rw [copyWrites, Finset.mem_union, mem_copyLocal]
  rintro (bad | bad)
  · omega
  · exact away bad

theorem FullInput.keep (h : FullInput p q A t s) (lay : GramLayout W p q m n)
    (fr : SameOutside (copyWrites p m n) s u) : FullInput p q A t u := by
  have hp := lay.pLow
  refine ⟨(fr 210 ?_).trans h.dim, (fr 211 ?_).trans h.pivot, (fr 212 ?_).trans h.original,
    (fr 216 ?_).trans h.count, ?_⟩
  case refine_5 =>
    intro j hj a
    have lt := Edge.flat_bound (⟨j, by omega⟩ : Fin (n+1)) a
    rw [Nat.add_assoc, fr _ (source_free lay lt), ← Nat.add_assoc]
    exact h.xs j hj a
  all_goals rw [copyWrites, Finset.mem_union, mem_copyLocal, mem_rg]; omega

theorem Packed.flat_bits (h : Packed s q A t) (hx : Small w A t) (hk : k < (n+1)*m) :
    ramBits (s (q+k)) ≤ w := by
  let i : Fin ((n+1)*m) := ⟨k,hk⟩
  have word := h i.divNat.val (Nat.le_of_lt_succ i.divNat.isLt) i.modNat
  rw [Nat.add_assoc, Edge.flat_index] at word
  exact word.symm ▸ hx.col i.divNat.val i.modNat

structure CopyInv (p q : ℕ) (A : Data m n) (t : Column m) (k : ℕ) (s : Mem) : Prop where
  input : FullInput p q A t s
  one : s 214 = 1
  count : s 26 = (k : ℤ)
  copied : ∀ j < (n+1)*m, k ≤ j → s (p+j) = s (q+j)

theorem CopyInv.control (h : CopyInv p q A t k s) (lay : GramLayout W p q m n) :
    CopyInv p q A t k (s.update ctl 1) := by
  have hc : ctl ∈ copyWrites p m n := Finset.mem_union_left _
    (mem_copyLocal.mpr (.inr (.inr (.inr (.inr rfl)))))
  have hp := lay.pLow
  have hq := lay.qLow
  refine ⟨h.input.keep lay ((SameOutside.refl _ s).update hc 1), ?_, ?_, ?_⟩
  · simp [show ctl = 256 from rfl, Finsupp.update_apply, h.one]
  · simp [show ctl = 256 from rfl, Finsupp.update_apply, h.count]
  · intro j hj hjk
    simp [show ctl = 256 from rfl, Finsupp.update_apply,
      show p+j ≠ 256 by omega, show q+j ≠ 256 by omega, h.copied j hj hjk]

theorem CopyInv.round (h : CopyInv p q A t (k+1) s) (lay : GramLayout W p q m n)
    (hx : Small w A t) (width : w ≤ (W.env 0).width) (hk : k < (n+1)*m) :
    ∃ u, ExactRun W (block copyOps) s u 5 (copyWrites p m n) ∧ CopyInv p q A t k u := by
  obtain ⟨u, path, one, count, word⟩ := copy_word lay hk h.one h.count h.input.original
    h.input.pivot ((h.input.xs.flat_bits hx hk).trans width)
  have sub : insert (p+k) copyLocal ⊆ copyWrites p m n :=
    Finset.insert_subset (Finset.mem_union_right _
      (mem_rg.mpr ⟨Nat.le_add_right .., by omega⟩)) Finset.subset_union_left
  have fr := path.frame.mono sub
  refine ⟨u, path.enlarge sub, h.input.keep lay fr, one, count, ?_⟩
  intro j hj hjk
  rw [fr _ (source_free lay hj)]
  rcases hjk.eq_or_lt with eq | gt
  · subst j; exact word
  · have hp := lay.pLow
    exact (path.frame _ (by rw [Finset.mem_insert, mem_copyLocal]; omega)).trans
      (h.copied j hj gt)

theorem copy_exact (lay : GramLayout W p q m n) (input : FullInput p q A t s)
    (hx : Small w A t) (width : w ≤ (W.env 0).width) :
    ∃ u, ExactRun W copyText s u (copyTicks m n) (copyWrites p m n) ∧ GramInput p q A t u := by
  obtain ⟨a, init, one, count⟩ := copyInit_exact lay input.dim input.count
  have start : CopyInv p q A t ((n+1)*m) a :=
    ⟨input.keep lay (init.frame.mono Finset.subset_union_left), one, count,
      fun _ hj hjk => False.elim (Nat.not_le_of_gt hj hjk)⟩
  have hc : ctl ∈ copyWrites p m n := Finset.mem_union_left _
    (mem_copyLocal.mpr (.inr (.inr (.inr (.inr rfl)))))
  have dim : (n+1)*m ≤ W.hi := (Nat.le_add_left ..).trans lay.pEnd
  obtain ⟨u, path, done, _⟩ := ExactRun.countdown (r := 26) (b := block copyOps)
    (I := CopyInv p q A t) (ticks := 5) lay.room hc dim
    (fun _ _ h => h.count) (fun _ _ h => h.control lay)
    (fun _ _ hk h => h.round lay hx width hk) start
  refine ⟨u, (init.enlarge Finset.subset_union_left).seq path, done.input.dim, done.input.pivot,
    done.input.original, done.one, done.input.count, done.input.xs, ?_⟩
  intro j hj a
  have lt := Edge.flat_bound (⟨j, by omega⟩ : Fin (n+1)) a
  rw [Nat.add_assoc, done.copied _ lt (Nat.zero_le _), ← Nat.add_assoc]
  exact done.input.xs j hj a

#print axioms copy_exact

end CVPRelease.GramRAM
