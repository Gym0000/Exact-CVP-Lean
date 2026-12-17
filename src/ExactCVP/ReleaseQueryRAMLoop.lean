import ExactCVP.ReleaseQueryRAMEntry

/-! # The completed suffix invariant for rectangular output -/

namespace CVPRelease.QueryRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun FitsTable TableAt)
open MatVec (Mat Vec)
open Spec (Basis)
open scoped Matrix
open LinftySVP.Algorithm.Structured.Named.Op (lower)

variable {W : Window} {s u : Memory} {m n p q r w k : ℕ} {e : ℤ}
  {X : Mat m n} {D : Mat n n} {A : Basis m n}

/-- At countdown k the header and all pairs with flat index at least k are final. -/
structure Filling (p q r : ℕ) (e : ℤ) (X : Mat m n) (D : Mat n n) (A : Basis m n)
    (k : ℕ) (s : Memory) : Prop where
  input : Input p q r e X D s
  header : Header r m n s
  counter : s 237 = (k : ℤ)
  done : ∀ i : Fin (m*n), k ≤ i.val → PairAt s (slot r i.val) (flat A i)

theorem Filling.control (h : Filling p q r e X D A k s) (lay : Layout W p q r m n) :
    Filling p q r e X D A k (s.update ctl 1) := by
  have hr := lay.destHigh
  have rc : r ≠ ctl := by change r ≠ 256; omega
  have sc : r+1 ≠ ctl := by change r+1 ≠ 256; omega
  have fr := (SameOutside.refl (writes r m n) s).update ctrl_write 1
  refine ⟨h.input.keep lay fr, ⟨?_,?_,?_,?_⟩, ?_, ?_⟩
  · simpa only [Finsupp.update_apply, ite_eq_right rc] using h.header.rows
  · simpa only [Finsupp.update_apply, ite_eq_right sc] using h.header.cols
  · simpa [show ctl = 256 from rfl, Finsupp.update_apply] using h.header.one
  · simpa [show ctl = 256 from rfl, Finsupp.update_apply] using h.header.base
  · simpa [show ctl = 256 from rfl, Finsupp.update_apply] using h.counter
  · intro i hi
    have lo := (lay.pair i).1
    have a : slot r i.val ≠ ctl := by change _ ≠ 256; omega
    have b : slot r i.val+1 ≠ ctl := by change _ ≠ 256; omega
    simpa only [PairAt, CVPRelease.Input.PairAt, Finsupp.update_apply, ite_eq_right a, ite_eq_right b]
      using h.done i hi

theorem Filling.step (i : Fin (m*n)) (h : Filling p q r e X D A (i.val+1) s)
    (lay : Layout W p q r m n) (fr : SameOutside (pairWrites (slot r i.val)) s u)
    (cnt : u 237 = (i.val : ℤ)) (out : PairAt u (slot r i.val) (flat A i)) :
    Filling p q r e X D A i.val u := by
  have hr := lay.destHigh
  have stable (a : ℕ) (low : 256 < a) (diff : a < slot r i.val ∨ slot r i.val+1 < a) :
      u a = s a := fr a (by rw [mem_pairWrites]; omega)
  have head : Header r m n u :=
    ⟨(stable r hr (by unfold slot; omega)).trans h.header.rows,
     (stable (r+1) (by omega) (by unfold slot; omega)).trans h.header.cols,
     (fr 236 (by rw [mem_pairWrites, slot]; omega)).trans h.header.one,
     (fr 238 (by rw [mem_pairWrites, slot]; omega)).trans h.header.base⟩
  refine ⟨h.input.keep lay (fr.mono (pair_sub i)), head, cnt, ?_⟩
  intro j hj
  rcases hj.eq_or_lt with eq | gt
  · exact Fin.ext eq ▸ out
  · obtain ⟨a,b⟩ := h.done j gt
    exact ⟨(stable _ (lay.pair j).1 (by unfold slot; omega)).trans a,
      (stable _ (by unfold slot; omega) (by unfold slot; omega)).trans b⟩

theorem loop_run (lay : Layout W p q r m n) (inp : Input p q r e X D s)
    (rep : Represents X e A) (bound : Bounds w e X D) (hw : width m n w ≤ W.width) :
    Runs W queryText s (ticks m n w) (writes r m n)
      (Filling p q r e X D (Rect.computeQuery A D) 0) := by
  obtain ⟨v, init, head, cnt⟩ := header_exact lay inp.args hw
  let I := Filling p q r e X D (Rect.computeQuery A D)
  have ready : I (m*n) v := ⟨inp.keep lay init.frame, head, cnt, fun i hi => by omega⟩
  have step (j : ℕ) (t : Memory) (hj : j < m*n) (h : I (j+1) t) :
      Runs W body t (bodyTicks n (width m n w)) (writes r m n) (I j) := by
    let i : Fin (m*n) := ⟨j,hj⟩
    apply (body_run i lay h.input rep bound hw h.header h.counter).mono (pair_sub i) le_rfl
    exact fun _ fr val => Filling.step i h lay fr val.1 val.2
  obtain ⟨u, k, path, cost, result, fr, pre⟩ := Runs.countdown (r := 237) (I := I)
    lay.room ctrl_write lay.total ready (fun _ _ h => h.counter)
    (fun _ _ h => h.control lay) step
  have whole := init.seq (show ExactRun W _ v u k (writes r m n) from ⟨path,fr,pre⟩)
  exact ⟨u, _, whole.steps, Nat.add_le_add_left cost 6, result, whole.frame, whole.writes⟩

#print axioms loop_run

end CVPRelease.QueryRAM
