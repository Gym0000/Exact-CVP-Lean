import ExactCVP.ReleaseGroupOrderEmit

/-!
# Returning pairs in chronological order

The second sweep considers original IDs in increasing order. The inner
loop always exits after zero or one executions. Its guard is signed, so
an arbitrary gap between equal-key IDs is allowed.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.GroupOrder
open Slots (home)
open StableLast (Area lastIDs)

variable {w : Window} {u src dst tab stop out b k : ℕ} {f : Fin u → ℕ}
variable {m v z : Memory} {i : Fin u} {xs ys : List (Fin u)}

def visit : Text := .seq probe (.whilePos r[27] emit)
def collect : Text := .seq (.atom (.const r[22] 0)) (Radix.sweep visit)
def afterSort : Text := .seq scatter collect

theorem afterSort_clean : coinFree (lowered afterSort) = true := rfl

/-- Reserve only the two words of each emitted pair in the write prefix. -/
def outputWrites (out g : ℕ) := Distinct.scanWrites out (2*g)

def afterWrites (stop out u g : ℕ) := Distinct.scanWrites stop u ∪ outputWrites out g

theorem guarded_run {post : Memory → Prop} {E : Finset ℕ}
    (room : 256 < w.hi) (ctrl : ctl ∈ E) (width : bits (m 27) ≤ (w.env 0).width)
    (stable : ∀ v, post v → post (v.update ctl 1))
    (off : ¬0 < m 27 → post m)
    (on : 0 < m 27 → Runs w emit m 7 E (fun v => post v ∧ v 27 = 0)) :
    Runs w (.whilePos r[27] emit) m 13 E post := by
  by_cases pos : 0 < m 27
  · obtain ⟨v,k,path,hk,⟨hv,zero⟩,fr,pre⟩ := on pos
    have yes : 0 < m (r[27] : Fin 256).val := pos
    have hz : v.update ctl 1 (r[27] : Fin 256).val = 0 := by
      simp [Finsupp.update_apply, show ctl = 256 from rfl, zero]
    have no := not_lt.mpr (le_of_eq hz)
    have small : bits (v.update ctl 1 (r[27] : Fin 256).val) ≤ (w.env 0).width := by
      rw [hz]
      exact Nat.zero_le _
    exact ⟨_, 1+k+2+3, Steps.whileMore yes room width path (Steps.whileDone no room small),
      by omega, stable _ (stable _ hv), (fr.update ctrl 1).update ctrl 1,
      prefixIn_whileMore yes ctrl path pre (prefixIn_whileDone no ctrl)⟩
  · have no : ¬0 < m (r[27] : Fin 256).val := pos
    exact ⟨_, 3, Steps.whileDone no room width, by decide, stable _ (off pos),
      (SameOutside.refl E m).update ctrl 1, prefixIn_whileDone no ctrl⟩

theorem visit_run (lay : Layout w src dst tab stop out u b)
    (data : Resident src dst tab stop out b f m) (ends : Ends stop f m)
    (hk : k < u) (idx : m 20 = (k : ℤ)) (one : m 23 = 1)
    (h : Buffer out f (kept f k) m) :
    Runs w visit m 23 (Radix.inner out (2*(lastIDs f).length)) (Buffer out f (kept f (k+1))) := by
  let i : Fin u := ⟨k,hk⟩
  let E := Radix.inner out (2*(lastIDs f).length)
  have sub : Radix.auxRegs ∪ E ⊆ E :=
    Finset.union_subset (Radix.aux_inner ..) (Finset.Subset.refl _)
  refine Runs.mono ?_ sub (le_refl 23) (fun _ _ a => a)
  apply (probe_run (i := i) lay data ends idx one).seq (j := 13)
  rintro v fr ⟨st,size,flag⟩
  have high := lay.dest.high
  have keep := h.keep high (fr.mono Finset.subset_union_right)
  have dest := (fr 204 (by simp [Radix.auxRegs])).trans data.dest
  have unit := (fr 23 (by simp [Radix.auxRegs])).trans one
  have positive : 0 < v 27 ↔ i ∈ lastIDs f := by rw [flag, test_pos]
  have width := test_width lay.scratch.count f i
  rw [← flag] at width
  apply guarded_run lay.scratch.room (by simp [E,Radix.inner]) width
  · intro z hz
    exact hz.keep high ((SameOutside.refl Distinct.working z).update
      (by simp [Distinct.working,Radix.motion]) 1)
  · intro off
    rw [kept_step f hk, ite_eq_right (mt positive.mpr off)]
    exact keep
  · intro on
    have hit := positive.mp on
    have le := kept_le f (k+1)
    rw [kept_step f hk, ite_eq_left hit] at le ⊢
    have space : (kept f k).length < (lastIDs f).length := by simp at le; omega
    have fit := space.trans_le (StableLast.lastIDs_length f)
    refine (emit_run lay.dest fit dest keep.count st size unit).mono (pair_inner space) le_rfl ?_
    rintro z fr' ⟨last,num,zero⟩
    exact ⟨keep.snoc high fr' last num,zero⟩

/-- This is also the final state of the full program. The Slots certificate
can be handed directly to KeyOrder.physical. -/
structure Result (src dst tab stop out b : ℕ) (f : Fin u → ℕ) (m : Memory) : Prop where
  slots : Slots.SortedSlots src dst tab b f (List.finRange u) m
  scratch : m 208 = (stop : ℤ)
  dest : m 204 = (out : ℤ)
  ends : Ends stop f m
  buffer : Buffer out f (lastIDs f) m

theorem output_frame (lay : Layout w src dst tab stop out u b)
    (data : Resident src dst tab stop out b f m) (ends : Ends stop f m)
    (fr : SameOutside (outputWrites out (lastIDs f).length) m v) :
    Resident src dst tab stop out b f v ∧ Ends stop f v := by
  have le := StableLast.lastIDs_length f
  have sub : outputWrites out (lastIDs f).length ⊆ Distinct.scanWrites out (2*u) := by
    intro p hp
    rw [outputWrites, Distinct.mem_scanWrites] at hp
    rw [Distinct.mem_scanWrites]
    omega
  have full := fr.mono sub
  exact ⟨data.frame lay lay.dest.high lay.keyOut lay.idOut lay.tabOut full,
    fun i => (other_range lay.scratch.high lay.stopOut full (Slots.home_lt f i)).trans (ends i)⟩

theorem reset_run (room : 256 < w.hi) :
    Runs w (.atom (.const r[22] 0)) m 1 {22} (fun v => v 22 = 0) := by
  apply Runs.atom
  · simp [Named.Op.lower]
  · simp [safeOp, Named.Op.lower, Op.instruction, memoryAddresses, operands,
      show bits (0 : ℤ) = 0 from rfl]
    omega
  · simp [Named.Op.lower, Op.writeAddress]
  · simp [Named.Op.lower, Op.eval]

theorem collect_run (lay : Layout w src dst tab stop out u b)
    (data : Resident src dst tab stop out b f m) (ends : Ends stop f m) :
    Runs w collect m (28*u+7) (outputWrites out (lastIDs f).length)
      (Result src dst tab stop out b f) := by
  let I (k : ℕ) (v : Memory) := Resident src dst tab stop out b f v ∧ Ends stop f v ∧
    Buffer out f (kept f k) v
  have stable : ∀ k {s v}, SameOutside Radix.motion s v → I k s → I k v := by
    rintro k s v fr ⟨read,e,buf⟩
    obtain ⟨read',e'⟩ := output_frame lay read e (fr.mono Finset.subset_union_left)
    exact ⟨read',e',buf.keep lay.dest.high (fr.mono Finset.subset_union_left)⟩
  have step : ∀ k, k < u → ∀ s, s 20 = (k : ℤ) → s 23 = 1 → I k s →
      Runs w visit s 23 (Radix.inner out (2*(lastIDs f).length)) (I (k+1)) := by
    rintro k hk s idx one ⟨read,e,buf⟩
    apply (visit_run lay read e hk idx one buf).result
    intro v fr next
    obtain ⟨read',e'⟩ := output_frame lay read e (fr.mono Finset.subset_union_right)
    exact ⟨read',e',next⟩
  have sub : ({22} : Finset ℕ) ⊆ outputWrites out (lastIDs f).length := by
    simp [outputWrites, Distinct.mem_scanWrites]
  rw [show 28*u+7 = 1+(3+(u*((23+2)+3)+3)) by omega]
  apply ((reset_run lay.scratch.room).mono sub le_rfl (fun _ _ h => h)).seq_same
  intro v fr zero
  obtain ⟨read,e⟩ := output_frame lay data ends fr
  have init : I 0 v := by
    refine ⟨read,e,?_,?_⟩
    · simpa using zero
    · simp
  apply (sweep_run I lay.scratch.room lay.scratch.count lay.dest.high read.sorted.saved.args.rows
    init stable step).result
  rintro z _ ⟨⟨r,ez,buf⟩,pos,ctrl⟩
  rw [kept_full] at buf
  exact ⟨r.slots pos ctrl,r.scratch,r.dest,ez,buf⟩

/-- Both linear passes on the actual resident outputs of sortAndScan.
No initial scratch, descriptor, counter or flag values are needed. -/
theorem afterSort_run (lay : Layout w src dst tab stop out u b)
    (slots : Slots.SortedSlots src dst tab b f (List.finRange u) m)
    (scratch : m 208 = (stop : ℤ)) (dest : m 204 = (out : ℤ)) :
    Runs w afterSort m (39*u+13) (afterWrites stop out u (lastIDs f).length)
      (Result src dst tab stop out b f) := by
  rw [show 39*u+13 = 11*u+6+(28*u+7) by omega]
  apply (scatter_run lay (resident_of_slots slots scratch dest)).seq
  exact fun _ _ h => collect_run lay h.1 h.2

#print axioms visit
#print axioms collect
#print axioms afterSort
#print axioms visit_run
#print axioms collect_run
#print axioms afterSort_run

end CVPRelease.GroupOrder
