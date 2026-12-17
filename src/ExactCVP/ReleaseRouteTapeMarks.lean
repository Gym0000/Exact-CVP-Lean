import ExactCVP.ReleaseRouteTapeList

/-! # Mark correspondence and separation

The memory relation used by the decoder is deliberately weaker than
full residency. For a fully resident input one can pass the saved mark
address to a later consumer of the record's value.
-/

namespace CVPRelease.RouteTape

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open TapeRAM (Resident Reads readsIn sources Accesses)
open Front (Bits cut number readDigit readRecord readList recordBits recordBits_eq)
open LinftySVP.Algorithm.Structured.Op renaming instruction → opInstr, eval → opEval,
  writeAddress → opWrite
open LinftySVP.Algorithm renaming bits → wordBits, addressBits → addrBits, Memory → Mem
open CVP.PairStream (Record)

variable {m : Mem} {q d e B p k u i j x a b : ℕ} {α : Type}

theorem resident_high {t : Bits (b+a)} (h : Resident m q t) :
    Resident m (q+b) (cut a b t).1 := by
  intro i
  rw [Nat.add_assoc]
  exact h (Fin.natAdd b i)

theorem resident_low {t : Bits (b+a)} (h : Resident m q t) :
    Resident m q (cut a b t).2 := fun i => h (Fin.castAdd a i)

theorem record_mark (f : Bits B → α) {t : Bits (recordBits B p k)} (h : Resident m q t) :
    ∃ y : Bits B, Resident m q y ∧ (readRecord p f k t).value = f y := by
  induction k with
  | zero => exact ⟨(cut (p+1) B t).2, resident_low h, rfl⟩
  | succ k ih => exact ih (resident_low (a := p+1) (b := recordBits B p k) h)

/-- The record at chronological index i really has the payload stored at
this absolute address, even if multiple payloads decode to the same value. -/
theorem list_mark (f : Bits B → α) {t : Bits (recordBits B p k*u)}
    (h : Resident m q t) {r : Record (Nat.pow 2 p) α}
    (atIndex : (readList (readRecord p f k) u t)[i]? = some r) :
    ∃ y : Bits B, Resident m (markStart q (recordBits B p k) u i) y ∧ r.value = f y := by
  induction u generalizing i with
  | zero => simp [readList] at atIndex
  | succ u ih =>
    let L := recordBits B p k
    cases i with
    | zero =>
      rw [readList, List.getElem?_cons_zero, Option.some.injEq] at atIndex
      subst r
      rw [markStart, Nat.add_sub_cancel, Nat.sub_zero]
      exact record_mark f (resident_high (a := L) (b := L*u) h)
    | succ i =>
      rw [readList, List.getElem?_cons_succ] at atIndex
      rw [markStart, show u+1-1-(i+1) = u-1-i by omega]
      exact ih (resident_low (a := L) (b := L*u) h) atIndex

/-- Lookup at a returned pointer, using the actual word in the mark array. -/
theorem Decoded.lookup (f : Bits B → α) {t : Bits (recordBits B p k*u)}
    (out : Decoded m q d e (recordBits B p k) u (readList (readRecord p f k) u t))
    (h : Resident m q t) (hi : i < u) :
    let xs := readList (readRecord p f k) u t
    let r := xs.get ⟨i, out.length.symm ▸ hi⟩
    m (d+i) = (RouteWord.route r : ℤ) ∧
      m (e+i) = (markStart q (recordBits B p k) u i : ℤ) ∧
      ∃ y : Bits B, Resident m (m (e+i)).toNat y ∧ r.value = f y := by
  obtain ⟨word, ptr⟩ := out.get i hi
  refine ⟨word, ptr, ?_⟩
  rw [ptr, Int.toNat_natCast]
  exact list_mark (i := i) f h (List.getElem?_eq_getElem (out.length.symm ▸ hi))

/-- In address order, each high read is in the routing suffix of some record. -/
theorem mem_listCells :
    x ∈ listCells q B p k u ↔ ∃ j < u,
      q+recordBits B p k*j+B ≤ x ∧ x < q+recordBits B p k*(j+1) := by
  induction u with
  | zero => simp [listCells]
  | succ u ih =>
    rw [listCells, Finset.mem_union, routeCells, mem_rg, ih]
    have last : q+recordBits B p k*u+B+(k+1)*(p+1) = q+recordBits B p k*(u+1) := by
      rw [Nat.mul_succ (recordBits B p k) u, recordBits_eq]
      omega
    rw [last]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact ⟨u, Nat.lt_succ_self _, h⟩
      · exact ⟨j, Nat.lt_succ_of_lt hj, h⟩
    · rintro ⟨j, hj, h⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
      · exact .inl h
      · exact .inr ⟨j, hlt, h⟩

/-- Union of the mark intervals in chronological order. -/
def markCells (q B p k u : ℕ) : Finset ℕ :=
  (Finset.range u).biUnion fun i => rg (markStart q (recordBits B p k) u i) B

theorem mem_markCells :
    x ∈ markCells q B p k u ↔ ∃ i < u, x ∈ rg (markStart q (recordBits B p k) u i) B := by
  simp [markCells]

theorem record_disjoint (lo : 256 < q) :
    Disjoint (rg q B) (allowed (routeCells q B p k)) := by
  apply Finset.disjoint_left.mpr
  intro x hx ht
  rw [mem_allowed, routeCells, mem_rg] at ht
  rw [mem_rg] at hx
  omega

theorem marks_disjoint (lo : 256 < q) :
    Disjoint (markCells q B p k u) (allowed (listCells q B p k u)) := by
  apply Finset.disjoint_left.mpr
  intro x hx ht
  obtain ⟨i, _, h⟩ := mem_markCells.mp hx
  rw [mem_rg, markStart] at h
  rcases mem_allowed.mp ht with low | high
  · omega
  obtain ⟨j, _, left, right⟩ := mem_listCells.mp high
  rcases lt_or_ge j (u-1-i) with before | after
  · have := Nat.mul_le_mul_left (recordBits B p k) (show j+1 ≤ u-1-i from before)
    omega
  · have := Nat.mul_le_mul_left (recordBits B p k) after
    omega

#print axioms Decoded.lookup
#print axioms marks_disjoint

end CVPRelease.RouteTape
