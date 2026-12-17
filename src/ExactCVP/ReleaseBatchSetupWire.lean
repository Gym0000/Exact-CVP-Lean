import ExactCVP.ReleaseBatchSetupFinish

/-! Composition through the resident query. No service code or service behavior
is part of this deterministic contract. -/
namespace CVPRelease.BatchSetup

open LinftySVP.Algorithm (Memory)
open LinftySVP.Algorithm.Structured (SameOutside)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis svpBits)
open MatVec (Mat)

variable {x free m r n b l : ℕ} {e : ℤ} {X : Mat m r} {Q : Basis m r}
    {s u : Memory}

/-- One window covers the encoder reservation and the actual decoder frontier. -/
def window (free m r n b l : ℕ) := Issued.window (p free m r n) m r b l 0

theorem room : F free m r n l ≤ (window free m r n b l).hi := le_max_right ..

theorem wire_keeps (hi : 258 ≤ free) (fr : SameOutside (wireWrites free m r n l) s u)
    (i : ℕ) (cond : 230 ≤ i ∧ i ≤ 235 ∨ 239 ≤ i ∧ i < 256 ∨
      258 ≤ i ∧ i < fields free m r n ∨ Issued.out (p free m r n) l ≤ i) :
    u i = s i := by
  have high : free ≤ fields free m r n := by unfold fields a score; omega
  apply fr
  simp only [wireWrites, Finset.mem_union, QueryRAM.wire_mem, Issued.mem_changes]
  unfold Issued.out p at *
  omega

/-- At every prefix only the identity square, field buffer and actual wire can
change in high memory. In particular all unused shot slots are untouched. -/
theorem keeps (hi : 258 ≤ free) (fr : SameOutside (writes free m r n l) s u)
    (i : ℕ) (cond : i = 230 ∨ i = 231 ∨ i = 232 ∨ i = 235 ∨ 239 ≤ i ∧ i < 256 ∨
      258 ≤ i ∧ i < a free m r n ∨ a free m r n + r*r ≤ i ∧ i < fields free m r n ∨
      Issued.out (p free m r n) l ≤ i) : u i = s i := by
  have low : free ≤ a free m r n := by unfold a score; omega
  have sq := square_end free m r n
  apply fr
  simp only [writes, Finset.mem_union, mem_prepare, beginWrites, linkWrites,
    Finset.mem_insert, Finset.mem_singleton, wireWrites, QueryRAM.wire_mem,
    Issued.mem_changes, mem_finish]
  unfold Issued.out p at cond
  unfold p
  omega

/-- Resident fields, complete normalized bit stream and physical decoder ports. -/
structure Resident (x free n : ℕ) (e : ℤ) (X : Mat m r) (Q : Basis m r) (s : Memory) : Prop where
  encoded : QueryRAM.Encoded (fields free m r n) (p free m r n) (inputWidth e X) Q s
  desc : Issued.Descriptors (p free m r n) (a free m r n) r (svpBits Q).length 0 s
  clean : Guest.Clean (Issued.out (p free m r n) (svpBits Q).length) s
  reg : Registers x free m r n e s
  matrix : Edge.TableAt s x X
  identity : Edge.TableAt s (a free m r n) (1 : Mat r r)

/-- Composition stops at the prologue return, independently of the following host. -/
theorem wire_runs (h : Entry x free n e X Q s) :
    let l := (svpBits Q).length
    let b := inputWidth e X
    Runs (window free m r n b l) (.seq prepare Issued.text) s
      (prepareTicks r + (QueryRAM.wireTicks m r b + 12))
      (prepareWrites free m r n ∪ wireWrites free m r n l) (Resident x free n e X Q) := by
  intro l b
  apply (prepare_runs h ((bank_ge ..).trans room)).seq
  rintro t _ ⟨entry, reg, _⟩
  have run := Issued.runs h.layout entry h.pos h.rep (by
    rw [QueryRAM.identity_eq]
    exact h.rank_length)
  simp only [QueryRAM.identity_eq] at run
  apply run.result
  rintro v fr ⟨enc, desc, clean, data⟩
  have same := wire_keeps h.freeHigh (l := l) fr
  exact ⟨enc, desc, clean,
    ⟨data.args.rows, data.args.cols, data.args.left, data.args.denom,
      (same 239 (by omega)).trans reg.next, (same 240 (by omega)).trans reg.original⟩,
    data.left, data.right⟩

/-- Memory-level postcondition, including the zero target and every unused slot. -/
structure Ready (x free n : ℕ) (e : ℤ) (X : Mat m r) (Q : Basis m r) (s : Memory) : Prop
    extends Resident x free n e X Q s, Published x free m r n (svpBits Q).length s where
  zeros : ∀ i, free ≤ i → i < a free m r n → s i = 0
  shots : ∀ i, a free m r n + r*r ≤ i → i < fields free m r n → s i = 0

theorem Resident.keep (h : Resident x free n e X Q s) (hi : 258 ≤ x)
    (lay : Issued.Layout x (a free m r n) (fields free m r n) (p free m r n) m r)
    (fr : SameOutside finishWrites s u) : Resident x free n e X Q u := by
  have same (i : ℕ) (lo : 220 ≤ i) : u i = s i := fr _ (by rw [mem_finish]; omega)
  have hp := lay.high
  have ha := lay.rightHigh
  exact ⟨Issued.encoded_of_same lay.fieldHigh hp lay.fieldEnd h.encoded
      (fun i lo _ => same i (by omega)), desc_kept h.desc fr,
    fun i above => (same i (by unfold Issued.out at above; omega)).trans (h.clean i above),
    ⟨(same _ (by decide)).trans h.reg.rows, (same _ (by decide)).trans h.reg.cols,
      (same _ (by decide)).trans h.reg.base, (same _ (by decide)).trans h.reg.denom,
      (same _ (by decide)).trans h.reg.next, (same _ (by decide)).trans h.reg.original⟩,
    fun i j => (same _ (by omega)).trans (h.matrix i j),
    fun i j => (same _ (by omega)).trans (h.identity i j)⟩

theorem runs (h : Entry x free n e X Q s) :
    let l := (svpBits Q).length
    let b := inputWidth e X
    Runs (window free m r n b l) text s (ticks m r b)
      (writes free m r n l) (Ready x free n e X Q) := by
  intro l b
  apply (wire_runs h).seq
  intro t fr before
  obtain ⟨v, path, pub⟩ := finish_exact before.reg h.freeHigh
    ((Nat.le_add_right ..).trans h.below) (room (b := b)) before.desc
  have same := keeps h.freeHigh (l := l) (fr.union_trans path.frame)
  have hi := h.freeHigh
  have low : free ≤ a free m r n := by unfold a score; omega
  exact path.runs ⟨before.keep h.high h.layout path.frame, pub,
    fun i lo up => (same i (by omega)).trans (h.clean i lo),
    fun i lo up => (same i (by omega)).trans (h.clean i (by omega))⟩

#print axioms keeps
#print axioms wire_runs
#print axioms runs

end CVPRelease.BatchSetup
