import ExactCVP.ReleaseRoundStackCode

/-! # Uniform binary bounds for the two stack clocks -/

namespace CVPRelease.RoundStack

open LinftySVP.Algorithm (Memory State bits)
open RoundImage (Base Begin Core fixed)
open Spec (Coeff)
open TurnTable (Request)
open ScoreRAM (scoreWidth score_bits)

variable {m n : ℕ}

/-- The set used to price the initial memory excludes all five mutable words. -/
def sourceRegs : Finset ℕ :=
  insert 257 ((bank.map Fin.val).toFinset \ {150,151,169,170,171})

theorem mem_sourceRegs (i : ℕ) : i ∈ sourceRegs ↔ i = 257 ∨ fixed i := by
  simp only [sourceRegs, Finset.mem_insert, Finset.mem_sdiff, List.mem_toFinset,
    mem_bank, Finset.mem_singleton]
  unfold fixed
  omega

noncomputable def sourceWidth (v : Memory) :=
  sourceRegs.sup (fun i => bits (v i))

/-- A client can supply any common bound on exactly the persistent source words. -/
theorem source_le {v : Memory} {w : ℕ} :
    sourceWidth v ≤ w ↔ bits (v 257) ≤ w ∧ ∀ i, fixed i → bits (v i) ≤ w := by
  rw [sourceWidth, Finset.sup_le_iff]
  simp only [mem_sourceRegs]
  exact ⟨fun h => ⟨h 257 (.inl rfl), fun i hi => h i (.inr hi)⟩, by
    rintro ⟨parent, words⟩ i (rfl | hi)
    · exact parent
    · exact words i hi⟩

/-- The score width covers the flag even when both dimensions vanish. -/
def wordBound (r : Core m n) (w : ℕ) := max w (max r.top.size (scoreWidth r.width m n))
noncomputable def width (r : Core m n) := wordBound r (sourceWidth r.source)

def sideBound (r : Core m n) (w : ℕ) := TurnStack.cost r.top (wordBound r w) 119
noncomputable def side (r : Core m n) := sideBound r (sourceWidth r.source)
noncomputable def fee (r : Core m n) (k : ℕ) := side r + (k + side r)

theorem fee_eq (r : Core m n) (k : ℕ) :
    fee r k = k + 238 * (1 + 3*r.top.size + (width r+r.top.size+3)^2) := by
  change _ * 119 + (k + _ * 119) = _
  change (1 + 3*r.top.size + (width r+r.top.size+3)^2) * 119 +
    (k + (1 + 3*r.top.size + (width r+r.top.size+3)^2) * 119) = _
  omega

theorem fee_le {r : Core m n} {w : ℕ} (parent : bits (r.source 257) ≤ w)
    (words : ∀ i, fixed i → bits (r.source i) ≤ w) (k : ℕ) :
    fee r k ≤ sideBound r w + (k + sideBound r w) := by
  have le : sourceWidth r.source ≤ w := source_le.mpr ⟨parent, words⟩
  unfold fee side sideBound TurnStack.cost wordBound
  gcongr

variable {r : Core m n} {rs : List Request} {F d inc : ℕ} {s : State}
    {x : Option (Coeff n)}

theorem address_le (r : Core m n) : r.top.size ≤ width r :=
  (le_max_left ..).trans (le_max_right ..)

theorem counters (h : Begin r rs d F inc x s) :
    bits (s.mem 150) ≤ r.top.size ∧ bits (s.mem 151) ≤ r.top.size := by
  have table := h.tail.endAt
  have floor := h.floor
  have cap := h.capacity
  rw [h.tail.table.base, h.tail.table.length]
  exact ⟨Nat.size_le_size (show d ≤ r.top by omega),
    Nat.size_le_size (show rs.length ≤ r.top by omega)⟩

/-- Empty payloads are zero. A present key is bounded by the cleared instance
and the actual row resident below the incoming cursor. -/
theorem cache (base : Base r) (h : Begin r rs d F inc x s) :
    bits (s.mem 169) ≤ 1 ∧ bits (s.mem 170) ≤ r.top.size ∧
      bits (s.mem 171) ≤ scoreWidth r.width m n := by
  cases x with
  | none =>
    obtain ⟨tag, ptr, key⟩ := TurnWinner.empty_iff.mp h.prev
    rw [tag, ptr, key]
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  | some y =>
    obtain ⟨p, tag, ptr, key, row⟩ := TurnWinner.present_iff.mp h.prev
    have finish : p+n ≤ F := row.finish
    have cap := h.capacity
    rw [tag, ptr, key]
    exact ⟨le_rfl, Nat.size_le_size (show p ≤ r.top by omega),
      score_bits base.source.hx base.source.hv row.fit⟩

theorem bank_width (base : Base r) (h : Begin r rs d F inc x s) :
    TurnStack.width bank s.mem ≤ width r := by
  obtain ⟨parent, fixedFit⟩ := source_le.mp (le_refl (sourceWidth r.source))
  have first : sourceWidth r.source ≤ width r := le_max_left ..
  have addr := address_le r
  have key : scoreWidth r.width m n ≤ width r := (le_max_right ..).trans (le_max_right ..)
  have one : 1 ≤ scoreWidth r.width m n := by unfold scoreWidth; omega
  obtain ⟨cur, left⟩ := counters h
  obtain ⟨tag, best, val⟩ := cache base h
  have fit (i : ℕ) (hi : i ∈ bank.map Fin.val) : bits (s.mem i) ≤ width r := by
    rcases (mem_bank i).mp hi with hi | rfl | rfl | rfl | rfl | rfl
    · rw [h.tail.old.regs i hi]
      exact (fixedFit i hi).trans first
    · exact cur.trans addr
    · exact left.trans addr
    · exact tag.trans (one.trans key)
    · exact best.trans addr
    · exact val.trans key
  rw [TurnStack.width, h.tail.old.link, max_le_iff, Spill.width_le_iff]
  exact ⟨parent.trans first, fun i hi => fit _ (List.mem_map.mpr
    ⟨_, List.getElem_mem hi, rfl⟩)⟩

#print axioms sourceRegs
#print axioms mem_sourceRegs
#print axioms source_le
#print axioms fee_eq
#print axioms fee_le
#print axioms counters
#print axioms cache
#print axioms bank_width

end CVPRelease.RoundStack
