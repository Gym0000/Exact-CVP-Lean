import ExactCVP.ReleaseHotFramesWrapper

/-! # The handoff from the left stack frame to the right one -/
namespace CVPRelease.HotFrames

open LinftySVP.Algorithm (Program State Memory run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open TurnStack
open Spill (Reg Checked)
open Spec (Coeff)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)
open scoped RSA.Machine.Primitives

/-- After setup, 218 still points at the original integer shift. -/
structure Input {n : ℕ} (m F q : ℕ) (tag : Coeff n) (s : Memory) : Prop where
  entry : Entry F s
  rows : s 241 = (m : ℤ)
  cols : s 240 = (n : ℤ)
  shift : s 218 = (q : ℤ)
  low : 265 ≤ q
  room : q + n ≤ F
  data : Edge.RowAt s q tag

/-- Only the sixteen old words saved on the first push and the signed
parent are charged to the caller. The shift address comes from the layout. -/
structure Words (w : ℕ) (s : Memory) : Prop where
  link : bits (s 257) ≤ w
  bank : ∀ i ∈ left.bank, i ≠ 158 → bits (s i) ≤ w

/-- Registers and high data needed by the eventual search. -/
structure Stock {n : ℕ} (m F q : ℕ) (tag : Coeff n) (s u : Memory) : Prop where
  rows : u 241 = (m : ℤ)
  cols : u 240 = (n : ℤ)
  matrix : u 221 = s 221
  target : u 222 = s 222
  shift : u 158 = (q : ℤ)
  low : 265 ≤ q
  room : q + n ≤ F
  data : Edge.RowAt u q tag
  prior : ∀ i, 265 ≤ i → i < F → u i = s i

def leftBase (u : Memory) := (u 159).toNat

structure LeftRows {n : ℕ} (F G : ℕ) (xs : Rows n) (v : Memory) : Prop where
  count : v 157 = (xs.length : ℤ)
  pointer : v 159 = (leftBase v : ℤ)
  low : F + 18 ≤ leftBase v
  room : leftBase v + xs.length * n ≤ G
  data : Edge.TableAt v (leftBase v) xs.get

/-- Every unmodified low word is available, even if it was not saved. -/
structure LeftStart {n : ℕ} (m F q : ℕ) (tag : Coeff n) (s a : Memory)
    : Prop extends Start left F s a where
  stock : Stock m F q tag s a
  field : a 219 = s 219
  cache : a 233 = s 233
  original : a 218 = (q : ℤ)
  cursor : a 212 = ((F+18 : ℕ) : ℤ)
  clean : Guest.Clean (F+18) a
  unchanged : ∀ i, i < 265 → i ≠ 20 → i ≠ 21 → i ≠ 158 → i ≠ 212 → i ≠ 257 → a i = s i

/-- The second call receives the restored bank. The obsolete left
field and cache registers are deliberately absent. -/
structure RightStart {n : ℕ} (m F G q : ℕ) (tag : Coeff n) (s : Memory)
    (xs : Rows n) (a : Memory) : Prop where
  stock : Stock m F q tag s a
  field : a 232 = s 232
  cache : a 234 = s 234
  bank : ∀ i ∈ left.bank, i ≠ 158 → a i = s i
  first : LeftRows F G xs a
  count : a 41 = (xs.length : ℤ)
  pointer : a 218 = (leftBase a : ℤ)
  anchor : a 257 = (G : ℤ)
  parent : a G = s 257
  cursor : a 212 = ((G+8 : ℕ) : ℤ)
  clean : Guest.Clean (G+8) a

/-- G is the first return's actual clean frontier. -/
structure Output {n : ℕ} (m F G H q : ℕ) (tag : Coeff n) (s : Memory)
    (xs ys : Rows n) (v : Memory) : Prop where
  stock : Stock m F q tag s v
  anchor : v 257 = s 257
  first : LeftRows F G xs v
  second : ArrayAt (G+8) H 0 ys v
  cursor : v 212 = v 248
  published : v 225 = v 248
  clean : Entry (free v) v

variable {m F G H q w i n : ℕ} {tag : Coeff n} {xs ys : Rows n} {s u a v : Memory}

theorem Input.fits (h : Input m F q tag s) (le : F ≤ H) (words : Words w s) :
    Fits left (max w (addressBits H)) s := by
  refine ⟨words.link.trans (le_max_left ..), ?_, ?_⟩
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    change bits (s 218) ≤ _
    rw [h.shift]
    exact le_max_of_le_right (Nat.size_le_size ((Nat.le_add_right q n).trans (h.room.trans le)))
  · intro j hj away
    have neq : j ≠ 158 := by rintro rfl; exact away (by decide)
    exact (words.bank j hj neq).trans (le_max_left ..)

theorem Input.stock (h : Input m F q tag s)
    (shift : v 158 = s 218) (bank : ∀ j ∈ [221,222,240,241], v j = s j)
    (prior : ∀ j, 265 ≤ j → j < F → v j = s j) : Stock m F q tag s v := by
  have low := h.low
  have room := h.room
  exact ⟨(bank _ (by decide)).trans h.rows, (bank _ (by decide)).trans h.cols,
    bank _ (by decide), bank _ (by decide), shift.trans h.shift, low, room,
    fun j => (prior _ (by omega) (by omega)).trans (h.data j), prior⟩

theorem left_start (h : Input m F q tag s) (start : Start left F s a) :
    LeftStart m F q tag s a := by
  have unchanged (j : ℕ) (lo : j < 265) (a₀ : j ≠ 20) (a₁ : j ≠ 21)
      (a₂ : j ≠ 158) (a₃ : j ≠ 212) (a₄ : j ≠ 257) : a j = s j := by
    apply start.low lo (by rw [mem_control]; omega)
    simp [Transfers.touched, Transfers.writes, Transfers.dest, left, a₀, a₂]
  obtain ⟨_, cp, bank⟩ := start.bank left_legal
  have shift : a 158 = s 218 := (bank 158 (by decide)).trans (cp.sent _ List.mem_cons_self)
  refine ⟨start, h.stock shift ?_ start.prior, ?_, ?_, ?_, start.entry.cursor,
    start.entry.clean, unchanged⟩
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    exact unchanged j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact start.low (by decide) (by decide) (by decide)
  · exact start.low (by decide) (by decide) (by decide)
  · exact (start.low (by decide) (by decide) (by decide)).trans h.shift

theorem Back.shift (b : Back left F H 8 s xs u) : u 158 = s 218 := by
  obtain ⟨_, cp, bank⟩ := b.restored
  exact (bank 158 (by decide)).trans (cp.sent _ List.mem_cons_self)

theorem Back.bank (b : Back left F H 8 s xs u) (hi : i ∈ left.bank) (ne : i ≠ 158) :
    u i = s i := by
  have away : i ≠ 20 := by
    rintro rfl
    exact (by decide : 20 ∉ left.bank) hi
  exact b.old hi (by simp [Transfers.touched, Transfers.writes, Transfers.dest, left, ne, away])

theorem common (hi : i ∈ [221,222,240,241]) : i ∈ left.bank ∧ i ≠ 158 ∧
    i ∈ right.bank ∧ i ∉ Transfers.touched right.copy := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> decide

/-- No bound on any scratch output of the first guest is needed. -/
theorem Back.fits (b : Back left F H 8 s xs u) (pos : 0 < n) (fit : Fits left w s)
    (wide : addressBits H ≤ w) : Fits right w u := by
  refine ⟨by rw [b.anchor]; exact fit.parent, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact b.array.address.trans wide
    · obtain rfl := List.mem_singleton.mp hx
      exact (b.array.size pos).trans wide
  · intro j hj hn
    have cases : j = 158 ∨ j ∈ [221,222,240,241] := by
      change j ∈ [157,158,159,221,222,240,241] at hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
      have h₁ : j ≠ 157 := by rintro rfl; exact hn (by decide)
      have h₂ : j ≠ 159 := by rintro rfl; exact hn (by decide)
      omega
    rcases cases with rfl | mem
    · rw [b.shift]
      exact fit.source _ List.mem_cons_self
    · obtain ⟨old, ne, _⟩ := common mem
      rw [b.bank old ne]
      apply fit.old _ old
      have away : j ≠ 20 := by rintro rfl; exact (by decide : 20 ∉ left.bank) old
      simp [Transfers.touched, Transfers.writes, Transfers.dest, left, ne, away]

theorem Back.leftRows (b : Back left F H 8 s xs u) (high : 265 ≤ F)
    (ptr : v 159 = u 218) (cnt : v 157 = u 41)
    (same : ∀ j, 265 ≤ j → j < free u → v j = u j) :
    LeftRows F (free u) xs v := by
  have eq : leftBase v = base u := congrArg Int.toNat ptr
  have low : F + 18 ≤ base u := b.array.low
  have room := b.array.room
  refine ⟨cnt.trans b.array.count, ptr.trans (b.array.pointer.trans (congrArg Nat.cast eq.symm)),
    eq.symm ▸ low, ?_, ?_⟩
  · rw [eq]; exact room
  · rw [eq]
    intro j r
    have := Edge.flat_bound j r
    exact (same _ (by omega) (by omega)).trans (b.array.rows j r)

theorem right_start (h : Input m F q tag s) (b : Back left F H 8 s xs u)
    (start : Start right (free u) u a) : RightStart m F (free u) q tag s xs a := by
  have high := h.entry.high
  have up := (left.up F).le.trans b.array.le
  obtain ⟨_, cp, bank⟩ := start.bank right_legal
  have ptr : a 159 = u 218 := (bank 159 (by decide)).trans (cp.sent _ List.mem_cons_self)
  have cnt : a 157 = u 41 := (bank 157 (by decide)).trans
    (cp.sent _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have old (j : ℕ) (hj : j ∈ left.bank) (ne : j ≠ 158) : a j = s j := by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hj
    have avoid := left_legal.valid.away hr
    have mv : r.val ∉ Transfers.touched right.copy := by
      have dis : ∀ x ∈ left.regs, x.val ∉ Transfers.touched right.copy := by
        simp [left, right, Transfers.touched, Transfers.writes, Transfers.dest]
      exact dis _ hr
    exact (start.low (by omega) avoid mv).trans (b.bank (List.mem_map_of_mem hr) ne)
  have shift : a 158 = s 218 :=
    (start.low (by decide) (by decide) (by decide)).trans b.shift
  have prior (j : ℕ) (lo : 265 ≤ j) (lt : j < F) :=
    (start.prior j lo (lt.trans_le up)).trans (b.prior j lo lt)
  refine ⟨h.stock shift (fun _ mem => old _ (common mem).1 (common mem).2.1) prior,
    old _ (by decide) (by decide), old _ (by decide) (by decide), old,
    b.leftRows high ptr cnt start.prior, ?_, ?_, start.anchor, start.parent.trans b.anchor,
    start.entry.cursor, start.entry.clean⟩
  · exact (start.low (by decide) (by decide) (by decide)).trans b.array.count
  · have eq : leftBase a = base u := congrArg Int.toNat ptr
    rw [eq]
    exact (start.low (by decide) (by decide) (by decide)).trans b.array.pointer

theorem output (h : Input m F q tag s) (l : Back left F H 8 s xs u)
    (r : Back right (free u) H 0 u ys v) : Output m F (free u) H q tag s xs ys v := by
  have up := (left.up F).le.trans l.array.le
  have prior (j : ℕ) (lo : 265 ≤ j) (lt : j < F) :=
    (r.prior j lo (lt.trans_le up)).trans (l.prior j lo lt)
  have old (j : ℕ) (hj : j ∈ [221,222,240,241]) : v j = s j := by
    obtain ⟨le, ne, ri, away⟩ := common hj
    exact (r.old ri away).trans (l.bank le ne)
  have shift := (r.old (i := 158) (by decide) (by decide)).trans l.shift
  obtain ⟨_, cp, bank⟩ := r.restored
  have ptr : v 159 = u 218 := (bank 159 (by decide)).trans (cp.sent _ List.mem_cons_self)
  have cnt : v 157 = u 41 := (bank 157 (by decide)).trans
    (cp.sent _ (List.mem_cons_of_mem _ List.mem_cons_self))
  exact ⟨h.stock shift old prior, r.anchor.trans l.anchor,
    l.leftRows h.entry.high ptr cnt r.prior, r.array, r.cursor, r.published,
    r.entry (h.entry.high.trans up)⟩

#print axioms Input.fits
#print axioms Back.fits
#print axioms left_start
#print axioms right_start
#print axioms output

end CVPRelease.HotFrames
