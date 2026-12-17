import ExactCVP.ReleaseGroupSliceRun

/-! # Return, machine cost and an interface entirely in terms of entry memory -/

namespace CVPRelease.GroupSlice

open LinftySVP.Algorithm (Memory State Program run addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (tableView RegionFits)
open Split (IntTable)

variable {W : Window} {s v : Memory} {r g m j a k c L : ℕ} {B : Bases}
  {is : List (Fin r)} {X Y : IntTable r m} {D : IntTable r 2} {P : Program} {t : State}

/-- The execution has exactly the stated duration. The polynomial counts
the bit costs of actual operand and address widths, including the caller PC. -/
structure Returned (W : Window) (L : ℕ) (B : Bases) (r g m k : ℕ)
    (P : Program) (t z : State) : Prop
    extends DistinctRows.Placed W L groupSlice P t z (ticks k m) (ticks k m) (writes B k m) where
  returnPC : z.pc = t.pc+101
  priced : z.time ≤ t.time + timeBound k m W.width (addressBits (max W.hi L))
  protectedInputs : ∀ i ≤ ticks k m, ∀ u ∈ (run P i t).support, Preserved B r g m k t.mem u.mem

theorem groupSlice_placed (l : Layout W B r g m c) (room : is.length ≤ c)
    (args : Args B r m j t.mem) (data : Tables B X Y D t.mem) (h : Slice B g j a is t.mem)
    (fit : Fits (W.env 0).width X Y D) (live : t.halted = false)
    (code : At P t.pc (program t.pc)) (limit : t.pc+101 ≤ L) :
    ∃ z, Returned W L B r g m is.length P t z ∧ Result B g j a X Y D is t.mem z.mem ∧
      Chunks.Follows P t (accessLog B j a X Y D is) ∧
      (accessLog B j a X Y D is).length = ticks is.length m := by
  obtain ⟨_, path, res⟩ := groupSlice_exact l room args data h fit
  obtain ⟨z, pc, running, done, span, cost, write, frame⟩ :=
    path.toExactRun.placed (post := Result B g j a X Y D is t.mem) res P t rfl live code L limit
  exact ⟨z, ⟨⟨le_rfl, span.run, pc, running, span, cost, cost, done.saved.frame,
    path.writes, write, frame⟩, pc, cost.trans (Nat.add_le_add_left (time_le ..) _),
    fun i hi u hu => preserved l room (frame i hi u hu)⟩, done,
    path.accesses P t rfl live code, path.length⟩

/-- These two specification functions decode the published pair in memory. -/
def offset (B : Bases) (j : ℕ) (s : Memory) := (s (B.desc+2*j)).toNat
def lengthAt (B : Bases) (j : ℕ) (s : Memory) := (s (B.desc+2*j+1)).toNat

/-- Validity concerns only the selected descriptor and its own ID subarray.
All other group descriptions and IDs are unconstrained by this entry. -/
structure Valid (B : Bases) (r g j : ℕ) (s : Memory) : Prop where
  index : j < g
  start : 0 ≤ s (B.desc+2*j)
  positive : 0 < s (B.desc+2*j+1)
  bound : offset B j s + lengthAt B j s ≤ r
  ids : ∀ i < lengthAt B j s, 0 ≤ s (B.sorted+offset B j s+i) ∧
    s (B.sorted+offset B j s+i) < (r : ℤ)

def Valid.order (h : Valid B r g j s) : List (Fin r) :=
  List.ofFn fun i : Fin (lengthAt B j s) =>
    ⟨(s (B.sorted+offset B j s+i.val)).toNat, by have := h.ids i.val i.isLt; omega⟩

theorem Valid.length (h : Valid B r g j s) : h.order.length = lengthAt B j s :=
  List.length_ofFn

theorem Valid.slice (h : Valid B r g j s) : Slice B g j (offset B j s) h.order s := by
  have pos := h.positive
  refine ⟨h.index, ?_, by rw [h.length]; exact h.bound, (Int.toNat_of_nonneg h.start).symm,
    ?_, Radix.ids_iff.mp ?_⟩
  · rw [h.length, lengthAt]
    omega
  · rw [h.length, lengthAt, Int.toNat_of_nonneg pos.le]
  · intro i hi
    have lt := hi.trans_eq h.length
    simp only [order, List.getElem_ofFn, Int.toNat_of_nonneg (h.ids i lt).1]

theorem Slice.valid (h : Slice B g j a is s) : Valid B r g j s := by
  have off : offset B j s = a := by rw [offset, h.start, Int.toNat_natCast]
  have len : lengthAt B j s = is.length := by rw [lengthAt, h.count, Int.toNat_natCast]
  refine ⟨h.index, by rw [h.start]; omega, by rw [h.count]; exact_mod_cast h.positive,
    by rw [off, len]; exact h.bound, ?_⟩
  intro i hi
  rw [len] at hi
  rw [off, Radix.ids_iff.mpr h.stream i hi]
  exact ⟨by omega, by exact_mod_cast is[i].isLt⟩

theorem Valid.unique (h : Valid B r g j s) (sl : Slice B g j a is s) :
    offset B j s = a ∧ h.order = is := by
  have off : offset B j s = a := by rw [offset, sl.start, Int.toNat_natCast]
  refine ⟨off, List.ext_getElem ?_ ?_⟩
  · rw [h.length, lengthAt, sl.count, Int.toNat_natCast]
  · intro i hi hj
    apply Fin.ext
    simp only [order, List.getElem_ofFn, off, Radix.ids_iff.mpr sl.stream i hj, Int.toNat_natCast]

/-- A raw-memory entry with capacity r. No slice length, offset, source ID
list or logical table is furnished as an argument. -/
theorem from_memory (l : Layout W B r g m r) (args : Args B r m j t.mem)
    (h : Valid B r g j t.mem)
    (x : RegionFits t.mem B.mid (r*m) (W.env 0).width)
    (y : RegionFits t.mem B.delta (r*m) (W.env 0).width)
    (d : RegionFits t.mem B.pairs (r*2) (W.env 0).width)
    (live : t.halted = false) (code : At P t.pc (program t.pc)) (limit : t.pc+101 ≤ L) :
    let X := tableView t.mem B.mid r m
    let Y := tableView t.mem B.delta r m
    let D := tableView t.mem B.pairs r 2
    ∃ z, Returned W L B r g m (lengthAt B j t.mem) P t z ∧
      Result B g j (offset B j t.mem) X Y D h.order t.mem z.mem ∧
      List.ofFn (tableView z.mem B.outW (z.mem 22).toNat m) = h.order.map X ∧
      List.ofFn (tableView z.mem B.outZ (z.mem 22).toNat m) = h.order.map Y ∧
      List.ofFn (tableView z.mem B.outIDs (z.mem 22).toNat 2) = h.order.map D := by
  have room := (Nat.le_add_left ..).trans h.slice.bound
  have data : Tables B (tableView t.mem B.mid r m) (tableView t.mem B.delta r m)
      (tableView t.mem B.pairs r 2) t.mem := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨z, ret, post, _⟩ := groupSlice_placed l room args data h.slice
    ⟨x.rows, y.rows, d.rows⟩ live code limit
  rw [h.length] at ret
  exact ⟨z, ret, post, post.mid.view, post.delta.view, post.pairs.view⟩

#print axioms groupSlice_placed
#print axioms Valid.slice
#print axioms Valid.unique
#print axioms from_memory

end CVPRelease.GroupSlice
