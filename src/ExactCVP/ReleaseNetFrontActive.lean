import ExactCVP.ReleaseNetFrontHeader

/-! # Active branch, with no access to the reserved residue interval -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm renaming bits → ramBits, addressBits → addrBits
open LinftySVP.Algorithm.Structured.Op renaming eval → opEval, instruction → opInstr,
  writeAddress → opWrite
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.NetFront
open NetTape (Bits Tape binBits unpack)

variable {w : Window} {m z : LinftySVP.Algorithm.Memory} {p n H k l : ℕ} {x : Tape n H}

def offsetPrefix (x : Tape n H) := Residue.prefixBits (u x + 16) (offsetBlock x)
def magnitudePrefix (x : Tape n H) := Residue.prefixBits (v x) (magnitude x)
def absCandidate (x : Tape n H) :=
  Range.candidate (v x) (NetTape.word (magnitudePrefix x))

def activeReads (p : ℕ) (x : Tape n H) : Ticket.Reads :=
  PickTicket.tagReads (modPtr p H) (List.ofFn (offsetPrefix x)) ++
    ((signPtr p n H, Pilot.B.tag (sign x)) ::
      PickTicket.tagReads (signPtr p n H + 1) (List.ofFn (magnitudePrefix x)))

theorem multiplier_eq (x : Tape n H) :
    multiplier x = if sign x then -(absCandidate x : ℤ) else (absCandidate x : ℤ) := rfl

private theorem toSign_path (b : Bounds w p n H) (hu : u x ≤ H)
    (value : m 20 = (modulus x : ℤ)) (zero : m 22 = 0) (one : m 23 = 1)
    (ptr : m 223 = (resPtr p H : ℤ)) (len : m 224 = (Residue.budget n H 1 : ℤ)) :
    ∃ z, Ticket.Path w activeWrites (block toSign) m z 2 [] ∧
      z 221 = (modulus x : ℤ) ∧ z 200 = (signPtr p n H : ℤ) ∧ z 22 = 0 ∧ z 23 = 1 := by
  have room := b.room
  have fit := b.fit
  rw [← end_eq, signPtr] at fit
  have wp : addrBits (resPtr p H) ≤ (w.env 0).width :=
    address_word (i := resPtr p H) (by omega)
  have wl : addrBits (Residue.budget n H 1) ≤ (w.env 0).width :=
    address_word (i := Residue.budget n H 1) (by omega)
  have wm : addrBits (modulus x) ≤ (w.env 0).width :=
    (candidate_width (NetTape.offset (u x + 16) (offsetBlock x))).trans
      (by have := b.roomBits; omega)
  have safe : safeBlock w toSign m := by
    simp [toSign, safeBlock, safeOp, Named.Op.lower, opInstr, opEval, operands,
      memoryAddresses, Finsupp.update_apply, value, ptr, len, zero, show ramBits (0 : ℤ) = 0 from rfl]
    omega
  have wr : writesIn activeWrites toSign m := by simp [toSign, writesIn, Named.Op.lower, opWrite]
  refine ⟨_, Ticket.Path.block toSign safe wr, ?_⟩
  simp [toSign, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, value,
    zero, one, ptr, len, signPtr]

/-- The indirect load is at the first sign cell. Incrementing its pointer skips
exactly one tag even when the width of the magnitude is zero. -/
private theorem sign_path (b : Bounds w p n H) (r : Region w m (signPtr p n H) (signedBlock x))
    (ptr : m 200 = (signPtr p n H : ℤ)) (zero : m 22 = 0) (one : m 23 = 1)
    (j : m 215 = (v x : ℤ)) (saved : m 221 = (modulus x : ℤ)) :
    ∃ z, Ticket.Path w activeWrites (block readSign) m z 3
        [(signPtr p n H, Pilot.B.tag (sign x))] ∧
      z 205 = Pilot.B.tag (sign x) ∧ z 200 = ((signPtr p n H + 1 : ℕ) : ℤ) ∧
      z 201 = (v x : ℤ) ∧ z 221 = (modulus x : ℤ) := by
  have room := b.room
  have fit := r.fit
  have wp : addrBits (signPtr p n H) ≤ (w.env 0).width :=
    address_word (i := signPtr p n H) (by omega)
  have wj : addrBits (v x) ≤ (w.env 0).width :=
    (word_width (secondBits x)).trans ((bin_le H).trans (by have := b.roomBits; omega))
  have wo : ramBits (1 : ℤ) ≤ (w.env 0).width := address_word (by omega : 1 ≤ w.hi)
  have cell : m (signPtr p n H) = Pilot.B.tag (sign x) := r.data Weights.Pure.first
  have wt : ramBits (m (signPtr p n H)) ≤ (w.env 0).width := by
    rw [cell]
    exact (show ramBits (Pilot.B.tag (sign x)) ≤ 2 by cases sign x <;> decide).trans
      (by have := b.roomBits; omega)
  have safe : safeBlock w readSign m := by
    simp [readSign, safeBlock, safeOp, Named.Op.lower, opInstr, opEval,
      operands, memoryAddresses, Finsupp.update_apply, ptr, zero, one, j, wo,
      show ramBits (0 : ℤ) = 0 from rfl]
    omega
  have wr : writesIn activeWrites readSign m := by
    simp [readSign, writesIn, Named.Op.lower, opWrite]
  have obs : Ticket.Path.observations readSign m = [(signPtr p n H, Pilot.B.tag (sign x))] := by
    simp [readSign, Ticket.Path.observations, Ticket.observe, Named.Op.lower, opInstr, ptr, cell]
  have path := Ticket.Path.block readSign safe wr
  rw [obs] at path
  refine ⟨_, path, ?_⟩
  simp [readSign, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply,
    ptr, zero, one, cell, j, saved]

structure Outputs (P a : ℤ) (flag : ℤ) (m : LinftySVP.Algorithm.Memory) : Prop where
  active : m 220 = flag
  modulus : m 221 = P
  multiplier : m 222 = a

private theorem publish_path (b : Bounds w p n H) (hv : v x ≤ H)
    (val : m 20 = (absCandidate x : ℤ)) (tag : m 205 = Pilot.B.tag (sign x))
    (saved : m 221 = (modulus x : ℤ)) :
    ∃ z, Ticket.Path w activeWrites (block publish) m z 5 [] ∧
      Outputs (modulus x) (multiplier x) 1 z := by
  have room := b.room
  have large : 2 ≤ (w.env 0).width := by have := b.roomBits; omega
  have wa : addrBits (absCandidate x) ≤ (w.env 0).width :=
    (candidate_width (NetTape.word (magnitudePrefix x))).trans (by have := b.roomBits; omega)
  have small (t : ℤ) (h : ramBits t ≤ 2) : ramBits t ≤ (w.env 0).width := h.trans large
  have wt : ramBits (Pilot.B.tag (sign x)) ≤ (w.env 0).width := by
    apply small; cases sign x <;> decide
  have ws : ramBits (3 - Pilot.B.tag (sign x)) ≤ (w.env 0).width := by
    apply small; cases sign x <;> decide
  have wf : ramBits (3 - Pilot.B.tag (sign x) - Pilot.B.tag (sign x)) ≤ (w.env 0).width := by
    apply small; cases sign x <;> decide
  have safe : safeBlock w publish m := by
    simp [publish, safeBlock, safeOp, Named.Op.lower, opInstr, opEval, operands,
      memoryAddresses, Finsupp.update_apply, tag, val, wt, ws, wf,
      small 1 (by decide), small 3 (by decide)]
    omega
  have wr : writesIn activeWrites publish m := by
    simp [publish, writesIn, Named.Op.lower, opWrite]
  refine ⟨_, Ticket.Path.block publish safe wr, ?_⟩
  constructor <;> simp [publish, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply,
    saved, val, tag, multiplier_eq]
  cases sign x <;> norm_num [Pilot.B.tag]

/-- The first candidate is kept in 221 while the second is computed on a
disjoint prefix. No input about the old contents of either bank is used. -/
theorem active_path (b : Bounds w p n H) (e : Entry m p x) (a : Decoded p x m)
    (hu : u x ≤ H) (hv : v x ≤ H) :
    ∃ z, Ticket.Path w activeWrites activeText m z (15*(u x+16)+15*v x+42)
        (activeReads p x) ∧ Outputs (modulus x) (multiplier x) 1 z := by
  have wide := b.wide
  have r := e.regions b
  have rt : Region w m (modPtr p H) (offsetPrefix x) := r.offset.take (by omega)
  obtain ⟨y, f, val, zero, one⟩ := candidate_path b.room rt (by omega) a.ptr a.exp
  obtain ⟨d, g, saved, ptr, hz, ho⟩ := toSign_path b hu val zero one
    ((f.frame 223 (by simp)).trans a.residue) ((f.frame 224 (by simp)).trans a.reserved)
  have first := (Lookup.widenPath f candidate_sub).seq g
  have rs := r.signed.frame (first.frame.mono active_sub)
  obtain ⟨c, h, tag, next, len, keep⟩ := sign_path b rs ptr hz ho
    ((first.frame 215 (by simp)).trans a.right) saved
  have rm : Region w c (signPtr p n H + 1) (magnitudePrefix x) :=
    (rs.tail.frame (h.frame.mono active_sub)).take hv
  obtain ⟨t, i, mag, _, _⟩ := candidate_path b.room rm (by omega) next len
  obtain ⟨z, j, out⟩ := publish_path b hv mag ((i.frame 205 (by simp)).trans tag)
    ((i.frame 221 (by simp)).trans keep)
  have path := first.seq (h.seq ((Lookup.widenPath i candidate_sub).seq j))
  simp only [List.append_nil, List.cons_append, List.nil_append] at path
  rw [show 15*(u x+16)+15*v x+42 =
    15*(u x+16)+16+2+(3+(15*v x+16+5)) by omega]
  exact ⟨z, path, out⟩

#print axioms activeText
#print axioms active_path
end CVPRelease.NetFront
