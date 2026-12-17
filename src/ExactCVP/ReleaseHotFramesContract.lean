import ExactCVP.ReleaseHotFramesCode

/-! # Endpoint conventions for a caller suspended around one LIST -/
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

abbrev Rows (n : ℕ) := List (Coeff n)

/-- Decode addresses only after requiring the corresponding signed equalities. -/
def base (u : Memory) := (u 218).toNat
def free (u : Memory) := (u 248).toNat

/-- The table may be empty. It is allocated past the actual frame. The
parameter k leaves space for the next frame, including its link word. -/
structure ArrayAt {n : ℕ} (D H k : ℕ) (xs : Rows n) (u : Memory) : Prop where
  count : u 41 = (xs.length : ℤ)
  pointer : u 218 = (base u : ℤ)
  frontier : u 248 = (free u : ℤ)
  low : D ≤ base u
  room : base u + xs.length * n ≤ free u
  bound : free u + k ≤ H
  rows : Edge.TableAt u (base u) xs.get
  clean : Guest.Clean (free u) u

/-- Only the final link and the allocated high prefix are protected.
In particular 212 and 225 have no specified return values. -/
structure Return {n : ℕ} (slot : Slot) (a : State) (D H k : ℕ)
    (xs : Rows n) (b : State) : Prop where
  live : b.halted = false
  pc : b.pc = a.pc + (slot a.pc).length
  kept : Protected D a.mem b.mem
  array : ArrayAt D H k xs b.mem

/-- Bound only sources of transfers, the live parent and unmodified saved words. -/
structure Fits (d : Frame) (w : ℕ) (m : Memory) : Prop where
  parent : bits (m 257) ≤ w
  source : Transfers.bounded d.copy w m
  old : ∀ i ∈ d.bank, i ∉ Transfers.touched d.copy → bits (m i) ≤ w

/-- Memory after the register transfers and before the push. -/
structure Copied (d : Frame) (m u : Memory) : Prop where
  frame : SameOutside (Transfers.touched d.copy) m u
  sent : Transfers.loaded d.copy m u

/-- The whole entry bank and the actual high stack contents. -/
structure Start (d : Frame) (F : ℕ) (m a : Memory) : Prop where
  entry : Entry (d.limit F) a
  frame : SameOutside (d.putWrites F) m a
  anchor : a 257 = (F : ℤ)
  parent : a F = m 257
  prior : ∀ i, 265 ≤ i → i < F → a i = m i
  pushed : ∃ u, Copied d m u ∧ Pushed F d.regs u a

/-- The bank is compared to its state after the initial transfers.
No low-register stability is inherited from a LIST. -/
structure Back {n : ℕ} (d : Frame) (F H k : ℕ) (m : Memory) (xs : Rows n) (v : Memory)
    : Prop extends Protected F m v where
  array : ArrayAt (d.limit F) H k xs v
  cursor : v 212 = v 248
  published : v 225 = v 248
  restored : ∃ u, Copied d m u ∧ ∀ i ∈ d.bank, v i = u i

variable {d : Frame} {m u v a : Memory} {F D H k w i n : ℕ} {xs : Rows n}

theorem Frame.up (d : Frame) (F : ℕ) : F < d.limit F := by
  unfold Frame.limit top
  omega

theorem outside {ls : List Transfers.Link} (hi : 256 ≤ i) :
    i ∉ Transfers.touched ls := by
  simp only [Transfers.touched, Transfers.writes, Finset.mem_insert,
    List.mem_toFinset, List.mem_map, Transfers.dest]
  rintro (h | ⟨x, _, h⟩) <;> omega

theorem Copied.high (h : Copied d m u) (i : ℕ) (hi : 256 ≤ i) : u i = m i :=
  h.frame i (outside hi)

theorem Copied.width (h : Copied d m u) (ok : d.Legal) (fit : Fits d w m) :
    TurnStack.width d.regs u ≤ w := by
  refine max_le ?_ (Spill.width_le_iff.mpr ?_)
  · rw [h.high _ (by decide)]
    exact fit.parent
  intro j hj
  have mem := List.getElem_mem hj
  let r := d.regs[j]
  change bits (u r.val) ≤ w
  by_cases hit : r.val ∈ Transfers.touched d.copy
  · rw [Transfers.touched, Finset.mem_insert] at hit
    rcases hit with eq | hit
    · exact (ok.valid.away mem (mem_control.mpr (.inl eq))).elim
    · obtain ⟨x, hx, eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hit)
      rw [← eq, h.sent x hx]
      exact fit.source x hx
  rw [h.frame _ hit]
  exact fit.old _ (List.mem_map_of_mem mem) hit

theorem Start.bank (h : Start d F m a) (ok : d.Legal) :
    ∃ u, Copied d m u ∧ ∀ i ∈ d.bank, a i = u i := by
  obtain ⟨u, cp, pushed⟩ := h.pushed
  refine ⟨u, cp, ?_⟩
  intro i hi
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hi
  exact pushed.bank ok.valid hr

theorem Start.low (h : Start d F m a) (hi : i < 265)
    (ctl : i ∉ control) (mv : i ∉ Transfers.touched d.copy) : a i = m i := by
  obtain ⟨_, _, pushed⟩ := h.pushed
  have := pushed.high
  apply h.frame
  rw [Frame.putWrites, Finset.mem_union, mem_push]
  exact not_or.mpr ⟨mv, not_or.mpr ⟨ctl, by omega⟩⟩

theorem Back.old (h : Back d F H k m xs v)
    (mem : i ∈ d.bank) (away : i ∉ Transfers.touched d.copy) : v i = m i := by
  obtain ⟨_, cp, same⟩ := h.restored
  exact (same i mem).trans (cp.frame i away)

namespace ArrayAt

theorem le (a : ArrayAt D H k xs u) : D ≤ free u :=
  a.low.trans ((Nat.le_add_right ..).trans a.room)

theorem address (a : ArrayAt D H k xs u) : bits (u 218) ≤ addressBits H := by
  rw [a.pointer]
  exact Nat.size_le_size (show base u ≤ H from
    (Nat.le_add_right ..).trans (a.room.trans ((Nat.le_add_right ..).trans a.bound)))

theorem stop (a : ArrayAt D H k xs u) : bits (u 248) ≤ addressBits H := by
  rw [a.frontier]
  exact Nat.size_le_size (show free u ≤ H from (Nat.le_add_right ..).trans a.bound)

theorem size (a : ArrayAt D H k xs u) (pos : 0 < n) : bits (u 41) ≤ addressBits H := by
  rw [a.count]
  have len := Nat.le_mul_of_pos_right xs.length pos
  have := a.room
  have := a.bound
  exact Nat.size_le_size (show xs.length ≤ H by omega)

theorem keep (a : ArrayAt D H k xs u) (high : 265 ≤ D)
    (cnt : v 41 = u 41) (ptr : v 218 = u 218) (fin : v 248 = u 248)
    (same : ∀ i, 265 ≤ i → v i = u i) : ArrayAt D H k xs v := by
  have e : base v = base u := congrArg Int.toNat ptr
  have g : free v = free u := congrArg Int.toNat fin
  have lo := high.trans a.low
  have hi := high.trans a.le
  constructor
  · exact cnt.trans a.count
  · rw [e, ptr, a.pointer]
  · rw [g, fin, a.frontier]
  · rw [e]; exact a.low
  · rw [g, e]; exact a.room
  · rw [g]; exact a.bound
  · rw [e]
    intro j r
    exact (same _ (by omega)).trans (a.rows j r)
  · rw [g]
    exact fun i h => (same _ (hi.trans h)).trans (a.clean i h)

end ArrayAt

theorem Back.entry (h : Back d F H k m xs v) (hi : 265 ≤ F) : Entry (free v) v :=
  ⟨hi.trans ((d.up F).le.trans h.array.le), h.cursor.trans h.array.frontier, h.array.clean⟩

#print axioms Copied.width
#print axioms ArrayAt.size
#print axioms ArrayAt.keep
#print axioms Start.bank
#print axioms Back.entry

end CVPRelease.HotFrames
