import ExactCVP.ReleaseBurstPath

/-! Physical interface and frame facts. Neither the scratch registers nor
the output area have a precondition on their initial contents. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Burst

variable {w : Window} {u p m B q k n : ℕ} {right : Bool} {i j : Fin u}
variable {a v : Memory} {row : Array (Fin u)} {xs : List (Fin u)}

/-- Only two high intervals are needed. Both orders and touching endpoints work. -/
structure Layout (w : Window) (p m q B : ℕ) : Prop where
  src : 256 < p
  dst : 256 < q
  srcEnd : p + m ≤ w.hi
  dstEnd : q + 3*B ≤ w.hi
  separate : Disjoint (rg p m) (rg q (3*B))

theorem Layout.room (h : Layout w p m q B) : 256 < w.hi :=
  h.src.trans_le ((Nat.le_add_right ..).trans h.srcEnd)

theorem Layout.rows (h : Layout w p m q B) : m ≤ w.hi :=
  (Nat.le_add_left ..).trans h.srcEnd

theorem Layout.quota (h : Layout w p m q B) : B ≤ w.hi := by
  have := h.dstEnd
  omega

theorem Layout.next (h : Layout w p m q (B+1)) : Layout w p m (q+3) B := by
  have := h.dst
  have := h.dstEnd
  exact ⟨h.src, by omega, h.srcEnd, by omega,
    Disjoint.mono_right (rg_subset (by omega) (by omega)) h.separate⟩

theorem Layout.protect (h : Layout w p m q B) (le : n ≤ B) :
    Disjoint (writes q n) (rg p m) := by
  apply Finset.disjoint_left.mpr
  intro x hx hp
  rcases Finset.mem_union.mp hx with reg | dst
  · rw [mem_regs] at reg
    have := h.src
    have := (mem_rg.mp hp).1
    omega
  · exact Finset.disjoint_left.mp h.separate hp (rg_mono (Nat.mul_le_mul_left 3 le) dst)

/-- A parked input of any kind, including a previously emitted prefix. -/
theorem keep_words {x : ℕ} {ys : List ℤ} (high : 256 < x)
    (sep : Disjoint (rg x ys.length) (rg q (3*n))) (data : WordsAt a x ys)
    (fr : SameOutside (writes q n) a v) : WordsAt v x ys := by
  apply wordsAt_frame data fr
  apply Finset.disjoint_left.mpr
  intro z h hz
  rcases Finset.mem_union.mp h with reg | dst
  · rw [mem_regs] at reg
    have := (mem_rg.mp hz).1
    omega
  · exact Finset.disjoint_left.mp sep hz dst

/-- Width is required only when an ID will actually be used. -/
def Fits (w : Window) (i : Fin u) (xs : List (Fin u)) : Prop :=
  ∀ j ∈ xs, i.val.size ≤ (w.env 0).width ∧ j.val.size ≤ (w.env 0).width

theorem fits_of_size (bound : u ≤ 2^(w.env 0).width) : Fits w i xs :=
  fun j _ => ⟨Nat.size_le.mpr (i.isLt.trans_le bound), Nat.size_le.mpr (j.isLt.trans_le bound)⟩

theorem fits_of_high (bound : u ≤ w.hi) : Fits w i xs :=
  fun j _ => ⟨address_word (i.isLt.le.trans bound), address_word (j.isLt.le.trans bound)⟩

structure Fixed (p m : ℕ) (i : Fin u) (right : Bool) (a : Memory) : Prop where
  base : a 200 = (p : ℤ)
  rows : a 201 = (m : ℤ)
  incoming : a 202 = (i.val : ℤ)
  side : a 203 = (right.toNat : ℤ)

structure Args (p m : ℕ) (i : Fin u) (right : Bool) (B q : ℕ) (a : Memory) : Prop
    extends Fixed p m i right a where
  quota : a 204 = (B : ℤ)
  ptr : a 205 = (q : ℤ)

/-- One word per original position in chronological order. -/
def RowAt (a : Memory) (p : ℕ) (row : Array (Fin u)) : Prop :=
  WordsAt a p (Radix.encode row.toList)

theorem RowAt.get (h : RowAt a p row) (hk : k < row.size) : a (p+k) = (row[k].val : ℤ) := by
  have e := Radix.ids_iff.mpr h k (by simpa using hk)
  rw [Array.getElem_toList] at e
  exact e

theorem RowAt.take (h : RowAt a p row) (B : ℕ) :
    WordsAt a p (Radix.encode (row.toList.take B)) := by
  apply Radix.ids_iff.mp
  intro j hj
  rw [List.getElem_take]
  exact Radix.ids_iff.mpr h j _

structure Input (p : ℕ) (row : Array (Fin u)) (i : Fin u) (right : Bool)
    (B q : ℕ) (a : Memory) : Prop where
  args : Args p row.size i right B q a
  data : RowAt a p row

/-- The return contract on the three result registers. -/
structure Return (B q n : ℕ) (v : Memory) : Prop where
  count : v 20 = (n : ℤ)
  quota : v 204 = ((B-n : ℕ) : ℤ)
  ptr : v 205 = ((q+3*n : ℕ) : ℤ)

/-- Output at the exact `visit` type, also useful when an outer scan supplies an arrival. -/
structure Result (p : ℕ) (row : Array (Fin u)) (i : Fin u) (right : Bool)
    (B q : ℕ) (v : Memory) : Prop where
  saved : Fixed p row.size i right v
  data : RowAt v p row
  ret : Return B q (min B row.size) v
  out : WordsAt v q (encode (Chronology.visit row (make right i) B 0).out)
  ctrl : v ctl = 1

theorem Fixed.keep (h : Fixed p m i right a) (high : 256 < q)
    (fr : SameOutside (writes q n) a v) : Fixed p m i right v := by
  have eq (x : ℕ) (lo : 200 ≤ x) (hi : x ≤ 203) : v x = a x :=
    fr _ (by rw [mem_writes, mem_regs]; omega)
  exact ⟨(eq _ (by decide) (by decide)).trans h.base, (eq _ (by decide) (by decide)).trans h.rows,
    (eq _ (by decide) (by decide)).trans h.incoming, (eq _ (by decide) (by decide)).trans h.side⟩

theorem Input.keep (lay : Layout w p row.size q B) (h : Input p row i right B q a)
    (le : n ≤ B) (fr : SameOutside (writes q n) a v) :
    Fixed p row.size i right v ∧ RowAt v p row :=
  ⟨h.args.toFixed.keep lay.dst fr, wordsAt_frame h.data fr (by
    simpa only [Radix.encode, List.length_map, Array.length_toList] using lay.protect le)⟩

/-- Gate value at a loop boundary. -/
def gate (m k B : ℕ) : ℤ := if k = m then 0 else (B : ℤ)

structure Ready (p m : ℕ) (i : Fin u) (right : Bool) (B q k : ℕ) (a : Memory) : Prop
    extends Args p m i right B q a where
  count : a 20 = (k : ℤ)
  test : a 21 = gate m k B
  unit : a 22 = 1

theorem Ready.ctrl (h : Ready p m i right B q k a) :
    Ready p m i right B q k (a.update ctl 1) := by
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_⟩,?_,?_,?_⟩ <;>
    simp [Finsupp.update_apply, show ctl = 256 from rfl, h.base, h.rows, h.incoming, h.side,
      h.quota, h.ptr, h.count, h.test, h.unit]

theorem Ready.wide (h : Ready p m i right B q k a) (bound : B ≤ w.hi) :
    bits (a 21) ≤ (w.env 0).width := by
  rw [h.test, gate]
  split
  · exact Nat.zero_le _
  · exact address_word bound

end CVPRelease.Burst

