import ExactCVP.ReleaseGroupOrderCollect

/-!
# A single stable sort from just the key table

Fill the natural IDs in place and set the initial binary place. The
remaining argument registers survive the radix sort and dictionary scan.
In particular there is no call to a second sort.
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

/-- Initial register contents and the only required data. -/
structure Input (m : Memory) (src dst tab stop out b : ℕ) (f : Fin u → ℕ) : Prop where
  source : m 200 = (src : ℤ)
  stream : m 201 = (dst : ℤ)
  rows : m 202 = (u : ℤ)
  dest : m 204 = (out : ℤ)
  bits : m 206 = (b : ℤ)
  table : m 207 = (tab : ℤ)
  scratch : m 208 = (stop : ℤ)
  keys : KeysAt m src f

def fillOps : Ops := [.add r[28] r[201] r[20], .store r[28] r[20]]

def fill : Text := Radix.sweep (block fillOps)
def prepare : Text := .seq fill (.atom (.const r[203] 1))
def front : Text := .seq prepare Slots.sortAndScan
def groupOrder : Text := .seq front afterSort

theorem groupOrder_clean : coinFree (lowered groupOrder) = true := rfl

theorem groupOrder_size : (lowered groupOrder).size = 172 := rfl

theorem fillOps_run (a : Area w dst u) (ptr : m 201 = (dst : ℤ)) (hk : k < u)
    (idx : m 20 = (k : ℤ)) :
    Runs w (block fillOps) m 2 (insert (dst+k) Radix.auxRegs)
      (fun v => v (dst+k) = (k : ℤ)) := by
  have room := a.room
  have hi := a.bound
  have addr : ((dst : ℤ)+(k : ℤ)).toNat = dst+k := by omega
  have wp : addressBits dst ≤ (w.env 0).width := address_word (by omega)
  have wk : addressBits k ≤ (w.env 0).width := address_word (by omega)
  have wa := plus_width (w := w) (x := dst) (y := k) (by omega)
  apply Runs.block
  · simp [fillOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, idx, ptr, addr, wp, wk, wa]
    omega
  · simp [fillOps, writesIn, Named.Op.lower, Op.writeAddress, Op.eval, Radix.auxRegs,
      Finsupp.update_apply, ptr, idx, addr]
  · simp [fillOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, ptr, idx, addr]

theorem fill_run (a : Area w dst u) (ptr : m 201 = (dst : ℤ)) (rows : m 202 = (u : ℤ)) :
    Runs w fill m (7*u+6) (Distinct.scanWrites dst u)
      (fun v => WordsAt v dst (Radix.encode (List.finRange u))) := by
  let I (k : ℕ) (v : Memory) := v 201 = (dst : ℤ) ∧ ∀ j < k, v (dst+j) = (j : ℤ)
  have high := a.high
  have init : I 0 m := ⟨ptr,by simp⟩
  have stable : ∀ k {s v}, SameOutside Radix.motion s v → I k s → I k v := by
    rintro k s v fr ⟨p,h⟩
    have keep (j : ℕ) (hj : j = 201 ∨ 256 < j) :=
      fr j (by
        simp only [Radix.motion, Finset.mem_insert, Finset.mem_singleton, show ctl = 256 from rfl]
        omega)
    exact ⟨(keep _ (by decide)).trans p, fun j hj => (keep _ (by omega)).trans (h j hj)⟩
  have step : ∀ k, k < u → ∀ s, s 20 = (k : ℤ) → s 23 = 1 → I k s →
      Runs w (block fillOps) s 2 (Radix.inner dst u) (I (k+1)) := by
    rintro k hk s idx _ ⟨p,h⟩
    refine (fillOps_run a p hk idx).mono (Radix.slot_inner hk) le_rfl ?_
    intro v fr last
    refine ⟨(fr _ (by simp only [Finset.mem_insert, Radix.auxRegs, mem_rg]; omega)).trans p, ?_⟩
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt | rfl
    · exact (fr _ (by simp only [Finset.mem_insert, Radix.auxRegs, mem_rg]; omega)).trans (h j lt)
    · exact last
  rw [show 7*u+6 = 3+(u*((2+2)+3)+3) by omega]
  apply (Radix.sweep_run I a.room a.count high rows init stable step).result
  intro v _ h
  apply Radix.ids_iff.mp
  intro j hj
  simpa using h.2 j (by simpa using hj)

theorem prepare_run (a : Area w dst u) (ptr : m 201 = (dst : ℤ)) (rows : m 202 = (u : ℤ)) :
    Runs w prepare m (7*u+7) (StableLast.prepareWrites dst u)
      (fun v => v 203 = 1 ∧ WordsAt v dst (Radix.encode (List.finRange u))) := by
  apply (fill_run a ptr rows).seq (j := 1)
  intro v _ words
  apply (StableLast.setPlace_run a.room).result
  intro z fr place
  have high := a.high
  exact ⟨place,fun j => (fr _ (by simp only [Finset.mem_singleton]; omega)).trans (words j)⟩

theorem Input.frame (input : Input m src dst tab stop out b f)
    (lay : Layout w src dst tab stop out u b) (fr : SameOutside (StableLast.prepareWrites dst u) m v) :
    Input v src dst tab stop out b f := by
  have high := lay.base.buffers.work.high
  have reg (j : ℕ) (lo : 200 ≤ j) (hi : j ≤ 208) (ne : j ≠ 203) :=
    fr j (by rw [StableLast.mem_prepareWrites]; omega)
  refine ⟨(reg _ (by decide) (by decide) (by decide)).trans input.source,
    (reg _ (by decide) (by decide) (by decide)).trans input.stream,
    (reg _ (by decide) (by decide) (by decide)).trans input.rows,
    (reg _ (by decide) (by decide) (by decide)).trans input.dest,
    (reg _ (by decide) (by decide) (by decide)).trans input.bits,
    (reg _ (by decide) (by decide) (by decide)).trans input.table,
    (reg _ (by decide) (by decide) (by decide)).trans input.scratch, ?_⟩
  have low := lay.base.table.high
  have sep := lay.base.workSep
  unfold apart at sep
  intro i
  exact (fr _ (by rw [StableLast.mem_prepareWrites]; omega)).trans (input.keys i)

theorem sort_sub : Slots.sortWrites dst tab u ⊆ Distinct.sortDistinctWrites dst tab u := by
  apply Finset.union_subset Finset.subset_union_left
  apply Slots.footprint_sub.trans
  intro j hj
  rw [Slots.mem_writes, Slots.mem_regs] at hj
  apply Finset.mem_union_right
  rw [Distinct.mem_scanWrites]
  omega

theorem front_run (lay : Layout w src dst tab stop out u b) (bound : ∀ i, f i < 2^b)
    (input : Input m src dst tab stop out b f) :
    Runs w front m (b*(65*u+27)+24*u+18) (Distinct.sortDistinctWrites dst tab u)
      (fun v => Slots.SortedSlots src dst tab b f (List.finRange u) v ∧
        v 208 = (stop : ℤ) ∧ v 204 = (out : ℤ)) := by
  have sub := Finset.union_subset (StableLast.prepare_sub dst tab u) sort_sub
  rw [show b*(65*u+27)+24*u+18 = 7*u+7+(b*(65*u+27)+17*u+11) by omega]
  refine Runs.mono ?_ sub le_rfl (fun _ _ h => h)
  apply (prepare_run lay.base.buffers.work input.stream input.rows).seq
  rintro v fr ⟨place,words⟩
  have h := input.frame lay fr
  have args : Radix.Args v src dst u 1 := ⟨h.source,h.stream,h.rows,place⟩
  apply (Slots.sortAndScan_run lay.base.radix bound (StableLast.wordBits_pair lay.base.width)
    lay.space args h.keys words h.bits h.table).result
  intro z after slots
  have high := lay.base.buffers.work.high
  have low := lay.space.high
  have keep := after.mono sort_sub
  exact ⟨slots,(keep _ (by rw [Distinct.mem_sortDistinctWrites]; omega)).trans h.scratch,
    (keep _ (by rw [Distinct.mem_sortDistinctWrites]; omega)).trans h.dest⟩

/-- Worst-case instruction count including the terminal tests. -/
def ticks (u b : ℕ) := b*(65*u+27)+63*u+31

theorem ticks_le (u b : ℕ) : ticks u b ≤ 65*(b+1)*(u+1) := by
  unfold ticks
  rw [Nat.mul_add b, Nat.mul_left_comm b 65, Nat.mul_comm b 27]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
  omega

/-- Register bank plus three arrays of u words and the occupied output pairs. -/
def writes (dst tab stop out u g : ℕ) :=
  Distinct.sortDistinctWrites dst tab u ∪ afterWrites stop out u g

theorem mem_writes {j g : ℕ} : j ∈ writes dst tab stop out u g ↔
    (20 ≤ j ∧ j < 30) ∨ j = 203 ∨ j = 205 ∨ j = 206 ∨ j = 256 ∨
    (dst ≤ j ∧ j < dst+u) ∨ (tab ≤ j ∧ j < tab+u) ∨
    (stop ≤ j ∧ j < stop+u) ∨ (out ≤ j ∧ j < out+2*g) := by
  simp only [writes, afterWrites, outputWrites, Finset.mem_union, Distinct.mem_sortDistinctWrites,
    Distinct.mem_scanWrites]
  omega

/-- Main execution theorem. Only argument registers and keys are initialized. -/
theorem groupOrder_run (lay : Layout w src dst tab stop out u b) (bound : ∀ i, f i < 2^b)
    (input : Input m src dst tab stop out b f) :
    Runs w groupOrder m (ticks u b) (writes dst tab stop out u (lastIDs f).length)
      (Result src dst tab stop out b f) := by
  rw [show ticks u b = b*(65*u+27)+24*u+18+(39*u+13) by unfold ticks; omega]
  apply (front_run lay bound input).seq
  rintro v _ ⟨slots,scratch,dest⟩
  exact afterSort_run lay slots scratch dest

/-- A data-independent footprint and factored budget. -/
theorem groupOrder_uniform (lay : Layout w src dst tab stop out u b) (bound : ∀ i, f i < 2^b)
    (input : Input m src dst tab stop out b f) :
    Runs w groupOrder m (65*(b+1)*(u+1)) (writes dst tab stop out u u)
      (Result src dst tab stop out b f) := by
  refine (groupOrder_run lay bound input).mono ?_ (ticks_le u b) (fun _ _ h => h)
  intro j hj
  have := StableLast.lastIDs_length f
  rw [mem_writes] at hj ⊢
  omega

#print axioms fill
#print axioms prepare
#print axioms front
#print axioms groupOrder
#print axioms ticks
#print axioms groupOrder_clean
#print axioms fill_run
#print axioms front_run
#print axioms groupOrder_run
#print axioms groupOrder_uniform


end CVPRelease.GroupOrder
