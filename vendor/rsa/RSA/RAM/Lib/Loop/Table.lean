module

public import RSA.RAM.Lib.Loop.Walk

/-! Runtime output traversal with the same prefix invariant as Build.table_run. -/

@[expose] public section

namespace RSA.RAM.Lib.Loop

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.Machine.Primitives Compose

def writeAt (base : Fin 256) (offset : ℕ) : Text :=
  .seq (Build.addressText r[20] base offset)
    (.seq (.atom (.add r[20] r[20] r[180])) (.atom (.store r[20] r[21])))

def table (n : ℕ) (body : Text) (base : Fin 256) (offset : ℕ) : Text :=
  walk n (.seq body (writeAt base offset))

theorem table_clean (n : ℕ) {b : Text} (base : Fin 256) (off : ℕ)
    (h : coinFree (lowered b) = true) : coinFree (lowered (table n b base off)) = true :=
  walk_clean _ (Build.clean_seq h rfl)

theorem writeAt_run {w : Window} {m : Memory} {p off i : ℕ} (base : Fin 256)
    (room : ctl < w.hi) (low : 257 < p) (top : p+off+i < w.hi)
    (distinct : base.val ≠ 20) (ptr : m base.val = (p : ℤ))
    (idx : m 180 = (i : ℤ)) (wide : bits (m 21) ≤ (w.env 0).width) :
    Build.Trace w {20,p+(off+i)} (writeAt base off) m
      ((m.update 20 ((p+(off+i) : ℕ) : ℤ)).update (p+(off+i)) (m 21)) 4 := by
  let a := m.update 20 ((p+off : ℕ) : ℤ)
  have first := Build.address_run (m := m) r[20] base p off room
    (E := {20,p+(off+i)}) (by simp) distinct ptr (by omega)
  have ax : a 180 = (i : ℤ) := by simpa [a, Finsupp.update_apply] using idx
  have ap : a 20 = ((p+off : ℕ) : ℤ) := by simp [a]
  have second := Build.add_run (m := a) r[20] r[20] r[180] room
    (E := {20,p+(off+i)}) (by simp)
    (ap ▸ address_word (by omega)) (ax ▸ address_word (by omega))
  rw [ap, ax, ← Nat.cast_add] at second
  dsimp only [a] at second
  rw [Finsupp.update_idem, Nat.add_assoc] at second
  let b := m.update 20 ((p+(off+i) : ℕ) : ℤ)
  have bv : b 21 = m 21 := by simp [b, Finsupp.update_apply]
  have third := Build.store_run (m := b) r[20] r[21] (p+(off+i)) room
    (E := {20,p+(off+i)}) (by simp) (by simp [b]) (by omega) (bv ▸ wide)
  rw [bv] at third
  exact first.seq (second.seq third)

theorem table_run {w : Window} {m : Memory} {work : Finset ℕ} {p off t : ℕ}
    {body : Text} {ys : List ℤ} {base : Fin 256} {inv : Memory → Prop}
    (room : ctl < w.hi) (low : 257 < p) (top : p+off+ys.length ≤ w.hi)
    (loopSub : walkRegs ⊆ work) (addr : 20 ∈ work)
    (distinct : base.val ≠ 20) (ptr : ∀ u, inv u → u base.val = (p : ℤ))
    (away : ∀ j < ys.length, p+(off+j) ∉ work)
    (stable : ∀ {u v}, SameOutside (work ∪ rg (p+off) ys.length) u v → inv u → inv v)
    (gen : ∀ (i : ℕ) (hi : i < ys.length) (u : Memory), inv u → u 180 = (i : ℤ) →
      (∀ (j : ℕ) (hj : j < ys.length), j < i → u (p+(off+j)) = ys[j]) →
      Runs w body u t work (fun v => v 21 = ys[i] ∧ v 180 = (i : ℤ)))
    (wide : ∀ i : Fin ys.length, bits (ys.get i) ≤ (w.env 0).width)
    (init : inv m) :
    Runs w (table ys.length body base off) m (walkTicks ys.length (t+4))
      (work ∪ rg (p+off) ys.length) (fun u => WordsAt u (p+off) ys ∧ inv u) := by
  let E := work ∪ rg (p+off) ys.length
  let I (i : ℕ) (u : Memory) := inv u ∧ ∀ (j : ℕ) (hj : j < ys.length), j < i →
    u (p+(off+j)) = ys[j]
  have incl : work ⊆ E := Finset.subset_union_left
  have lp : walkRegs ⊆ E := loopSub.trans incl
  have freeze (k : ℕ) {u v : Memory} (fr : SameOutside walkRegs u v) (h : I k u) : I k v := by
    refine ⟨stable (fr.mono lp) h.1, ?_⟩
    intro j hj hk
    exact (fr _ (fun hit => away j hj (loopSub hit))).trans (h.2 j hj hk)
  have run := walk_run (n := ys.length) (body := .seq body (writeAt base off)) (t := t+4)
    room (by omega) lp I ⟨init, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩ freeze (by
      intro i u idx h
      have generated : Runs w body u t E
          (fun v => I i.val v ∧ v 21 = ys[i.val] ∧ v 180 = (i.val : ℤ)) :=
        (gen i.val i.isLt u h.1 idx h.2).mono incl le_rfl (fun v fr val =>
          ⟨⟨stable (fr.mono incl) h.1, fun j hj hj' => (fr _ (away j hj)).trans (h.2 j hj hj')⟩,val⟩)
      apply generated.seq_same
      rintro v _ ⟨⟨hv, prev⟩, val, ix⟩
      have out : p+(off+i.val) ∈ E := Finset.mem_union_right _ (mem_rg.mpr (by omega))
      have sub : ({20,p+(off+i.val)} : Finset ℕ) ⊆ E := by
        simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro (incl addr) out
      have wb : bits (v 21) ≤ (w.env 0).width := val ▸ wide i
      have wr := writeAt_run (p := p) (off := off) (i := i.val) base room low (by omega)
        distinct (ptr v hv) ix wb
      apply (Matrix.RT.trace_run wr (P := fun z => I (i.val+1) z ∧ z 180 = (i.val : ℤ)) ?_).mono
        sub le_rfl (fun _ _ h => h)
      refine ⟨⟨stable (wr.frame.mono sub) hv, ?_⟩, ?_⟩
      · intro j hj hj'
        by_cases eq : j = i.val
        · subst j; simpa using val
        · have ne : p+(off+j) ≠ p+(off+i.val) := by omega
          have na : p+(off+j) ≠ 20 := by omega
          simpa only [Finsupp.update_apply, ite_eq_right ne, ite_eq_right na] using prev j hj (by omega)
      · have ne : 180 ≠ p+(off+i.val) := by omega
        simpa [Finsupp.update_apply, ne] using ix)
  exact run.result (fun u _ h => ⟨fun i => by
    simpa only [Nat.add_assoc, List.get_eq_getElem] using h.1.2 i.val i.isLt i.isLt, h.1.1⟩)

end RSA.RAM.Lib.Loop
