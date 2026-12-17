import ExactCVP.ReleaseBucketOrder
import ExactCVP.ReleaseLabelMaterial

/-!
# Hashing with the matrix before the offset

The record loop needs the three tagged arrays below the key buffers. The
two read pointers inside the row loop advance independently. In particular
the matrix and offset may occupy the opposite order from the pilot wire.
-/

namespace CVPRelease.FlexBucket

open LinftySVP.Algorithm (Memory)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Pilot.B Pilot.B.HashRAM

variable {w : Window} {m s : Memory} {u n k ep ap xp l r : ℕ}
  {e : Fin k → Bool} {a : Fin k → Fin n → Bool} {x : Fin u → Fin n → Bool}

/-- One iteration with two independent bounds for the read-only arrays. -/
theorem record_step {v : Fin n → Bool}
    (i : Fin u) (al : 256 < ap) (el : 256 < ep) (he : ep+k ≤ xp) (ha : ap+k*n ≤ xp)
    (hx : xp+u*n ≤ l) (hl : l+u ≤ r) (hr : r+u ≤ w.hi) (keys : 2^k ≤ w.hi)
    (rn : m 201 = (n : ℤ)) (rk : m 203 = (k : ℤ))
    (re : m 206 = (ep : ℤ)) (ra : m 207 = (ap : ℤ))
    (rl : m 209 = (l : ℤ)) (rr : m 210 = (r : ℤ))
    (offset : bitsAt m ep e) (rows : ∀ j, bitsAt m (ap+j.val*n) (a j))
    (input : bitsAt m (xp+i.val*n) v) (inv : cursor u n xp i.val m) :
    Runs w recordBody m (rowTicks k n + (5+2)) (temps ∪ {l+i.val, r+i.val})
      (fun z => cursor u n xp (i.val+1) z ∧ z (l+i.val) = (hash a v : ℤ) ∧
        z (r+i.val) = (Nat.xor (hash a v) (mask e) : ℤ)) := by
  have rowBd := rowEnd i hx
  have row := row_run el al (by omega) (by omega) (by omega) (by omega)
    keys rn rk re ra inv.2.1 offset rows input
  have sub : work 40 ⊆ temps ∪ ({l+i.val, r+i.val} : Finset ℕ) :=
    Finset.Subset.trans (work_temps (by decide)) Finset.subset_union_left
  apply seq_sub row sub
  rintro y fy ⟨left, right⟩
  have cur : cursor u n xp i.val y := by
    simp only [cursor, fy 40 (by simp [in_work]), fy 41 (by simp [in_work]),
      fy 42 (by simp [in_work]), fy 43 (by simp [in_work])]
    exact inv
  have next := recordNext_run (w := w) i (by omega) (by omega) (by omega) (by omega)
    ((fy 201 (by simp [in_work])).trans rn) ((fy 209 (by simp [in_work])).trans rl)
    ((fy 210 (by simp [in_work])).trans rr) cur
  have sub' : Finset.Ico 40 46 ⊆ temps ∪ ({l+i.val, r+i.val} : Finset ℕ) := by
    intro d hd
    simp only [Finset.mem_Ico, Finset.mem_union, mem_temps] at hd ⊢
    omega
  apply seq_sub next sub'
  rintro s fs ⟨advanced, p, q⟩
  obtain ⟨hb, hc⟩ := hash_keys_lt e a v
  have store := recordStores_run (by omega) (by omega) (by omega)
    (hb.le.trans keys) (hc.le.trans keys) p q
    ((fs 33 (by simp)).trans left) ((fs 34 (by simp)).trans right)
  apply store.mono Finset.subset_union_right le_rfl
  intro z f h
  refine ⟨?_, h⟩
  have keep (d : ℕ) (hd : d ≤ 256) : z d = s d := f d (by simp; omega)
  simp only [cursor, keep 40 (by decide), keep 41 (by decide), keep 42 (by decide),
    keep 43 (by decide)]
  exact advanced

/-- Preserve both previously written prefixes while extending them by one key. -/
theorem record_round
    (al : 256 < ap) (el : 256 < ep) (he : ep+k ≤ xp) (ha : ap+k*n ≤ xp)
    (hx : xp+u*n ≤ l) (hl : l+u ≤ r) (hr : r+u ≤ w.hi) (keys : 2^k ≤ w.hi)
    (rn : m 201 = (n : ℤ)) (rk : m 203 = (k : ℤ))
    (re : m 206 = (ep : ℤ)) (ra : m 207 = (ap : ℤ))
    (rl : m 209 = (l : ℤ)) (rr : m 210 = (r : ℤ))
    (te : Tagged m ep (List.ofFn e)) (ta : Tagged m ap (flat a)) (tx : Tagged m xp (flat x))
    (i : Fin u) (f : SameOutside (temps ∪ rg l u ∪ rg r u) m s)
    (inv : recordInv e a x xp l r i.val s) :
    Runs w recordBody s (rowTicks k n + (5+2)) (temps ∪ rg l u ∪ rg r u)
      (recordInv e a x xp l r (i.val+1)) := by
  have away (d : ℕ) (hd : 256 < d) (hd' : d < l) :
      d ∉ temps ∪ rg l u ∪ rg r u := by
    simp only [Finset.mem_union, mem_temps, mem_rg]
    omega
  have reg (d : ℕ) (hd : 200 ≤ d) (hd' : d < 256) : s d = m d := by
    apply f
    simp only [Finset.mem_union, mem_temps, mem_rg]
    omega
  have em := bitsAt_frame (ofFn_bits te) f (fun j => away _ (by omega) (by omega))
  have mat (j : Fin k) : bitsAt s (ap+j.val*n) (a j) := by
    have bd := rowEnd j ha
    exact bitsAt_frame (flat_bits ta j) f (fun t => away _ (by omega) (by omega))
  have bd := rowEnd i hx
  have input := bitsAt_frame (flat_bits tx i) f (fun t => away _ (by omega) (by omega))
  have step := record_step i al el he ha hx hl hr keys
    ((reg 201 (by decide) (by decide)).trans rn) ((reg 203 (by decide) (by decide)).trans rk)
    ((reg 206 (by decide) (by decide)).trans re) ((reg 207 (by decide) (by decide)).trans ra)
    ((reg 209 (by decide) (by decide)).trans rl) ((reg 210 (by decide) (by decide)).trans rr)
    em mat input inv.1
  have sub : temps ∪ ({l+i.val, r+i.val} : Finset ℕ) ⊆ temps ∪ rg l u ∪ rg r u := by
    intro d hd
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg, mem_temps] at hd ⊢
    omega
  apply step.mono sub le_rfl
  rintro z fr ⟨cur, out⟩
  refine ⟨cur, ?_⟩
  intro j hj
  by_cases eq : j = i
  · subst j
    exact out
  have ne : j.val ≠ i.val := fun h => eq (Fin.ext h)
  obtain ⟨left,right⟩ := inv.2 j (by omega)
  refine ⟨(fr _ ?_).trans left, (fr _ ?_).trans right⟩ <;>
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_temps] <;> omega

/-- The original hash text, including all three loops and their control writes. -/
theorem hash_run {Q h j out : ℕ}
    (hd : desc m u n k Q ep ap xp l r h j out)
    (ta : Tagged m ap (flat a)) (te : Tagged m ep (List.ofFn e)) (tx : Tagged m xp (flat x))
    (al : 256 < ap) (el : 256 < ep) (he : ep+k ≤ xp) (ha : ap+k*n ≤ xp)
    (hx : xp+u*n ≤ l) (hl : l+u ≤ r) (hr : r+u ≤ w.hi) (keys : 2^k ≤ w.hi) :
    Runs w hashCode m (hashTicks u n k) (temps ∪ rg l u ∪ rg r u)
      (fun z => KeysAt z l (fun i => hash a (x i)) ∧
        KeysAt z r (fun i => Nat.xor (hash a (x i)) (mask e))) := by
  obtain ⟨rn,ru,rk,_,_,re,ra,rx,rl,rr,_⟩ := hd
  have room : 256 < w.hi := by omega
  have hi : u ≤ w.hi := by omega
  have start := recordInit_run n room hi (by omega) ru rx
  have sub : temps ⊆ temps ∪ rg l u ∪ rg r u :=
    Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  unfold hashCode hashTicks
  apply seq_sub start sub
  intro y fy h
  have init : recordInv e a x xp l r 0 y := ⟨h, fun j hj => by omega⟩
  have loop : Runs w (.whilePos ⟨40, by decide⟩ recordBody) y (u*((rowTicks k n + (5+2))+3)+3)
      (temps ∪ rg l u ∪ rg r u) (recordInv e a x xp l r u) := by
    apply forward (I := recordInv e a x xp l r) room (sub ctl_mem_temps) hi init
    · exact fun _ _ h => h.1.1
    · exact fun _ _ h => record_stable (by omega) (by omega) h
    · intro i s fs inv
      exact record_round al el he ha hx hl hr keys rn rk re ra rl rr te ta tx i
        ((fy.mono sub).trans fs) inv
  exact loop.result fun _ _ h => ⟨fun i => (h.2 i i.isLt).1, fun i => (h.2 i i.isLt).2⟩

#print axioms hashCode
#print axioms hash_run

end CVPRelease.FlexBucket
