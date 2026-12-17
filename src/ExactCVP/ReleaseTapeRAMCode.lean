import ExactCVP.Draw
import ExactCVP.ReleaseDraw
import ExactCVP.ReleaseFlow
import ExactCVP.ReleaseWalk

/-!
# A resident tape and a scalar cartridge

The library entry takes a base in 200 and a length in 201. These words survive
both calls. The raw entry uses the length header in cell 0. In particular its
input payload is arbitrary and may already occupy the output range.
-/

namespace CVPRelease.TapeRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

/-- Half-open destination, specified entirely by two direct registers. -/
structure Args (m : LinftySVP.Algorithm.Memory) (p L : ℕ) : Prop where
  base : m 200 = (p : ℤ)
  len : m 201 = (L : ℤ)

/-- Actual base and exclusive limit consumed by the writer. -/
structure Prepared (m : LinftySVP.Algorithm.Memory) (p L : ℕ) : Prop extends Args m p L where
  start : m 206 = (p : ℤ)
  stop : m 208 = ((p + L : ℕ) : ℤ)

/-- The subtraction copies the base without reading a zero register. -/
def descriptorOps : Ops :=
  [.add r[208] r[200] r[201], .sub r[206] r[208] r[201]]

def tapeText : Text := .seq (block descriptorOps) Pilot.B.drawCode
def numberText : Text := .seq tapeText Draw.packText

/-- Standalone entry. The payload beginning at 1 carries no random seed. -/
def headerOps : Ops :=
  [.const r[200] 258, .const r[201] 0, .add r[201] r[0] r[201]]

def cartridge (body : Text) : Text := .seq (block headerOps) body

/-- Physical code with all jump destinations relocated to the given PC. -/
def image (t : Text) (pc : ℕ) : LinftySVP.Algorithm.Program :=
  fragment ctl (lowered t) pc

def tapeTicks (L : ℕ) := 2 + Pilot.B.drawTicks L
def numberTicks (L : ℕ) := tapeTicks L + Draw.ticks L

theorem tape_size : (lowered tapeText).size = 15 := rfl
theorem number_size : (lowered numberText).size = 30 := rfl
theorem tape_ticks (L : ℕ) : tapeTicks L = 8 * L + 8 := by
  rw [tapeTicks, Pilot.B.drawTicks_eq]
  omega
theorem number_ticks (L : ℕ) : numberTicks L = 17 * L + 15 := by
  rw [numberTicks, tape_ticks, Draw.ticks]
  omega

def descriptors : Finset ℕ := {206, 208}
def arguments : Finset ℕ := {200, 201}
def writerRegs : Finset ℕ := {20, 21, 22, 23, 256}
def tapeWrites (p L : ℕ) := descriptors ∪ writerRegs ∪ rg p L
def numberWrites (p L : ℕ) := descriptors ∪ Draw.writes ∪ rg p L

variable {w : Window} {p L : ℕ} {m u : LinftySVP.Algorithm.Memory}

theorem Args.of_ptrs (h : PtrsAt m [p,L]) : Args m p L :=
  ⟨ptrsAt_get h 0 (by simp), ptrsAt_get h 1 (by simp)⟩

theorem Args.frame {E : Finset ℕ} (h : Args m p L) (fr : SameOutside E m u)
    (a : 200 ∉ E) (b : 201 ∉ E) : Args u p L :=
  ⟨(fr _ a).trans h.base, (fr _ b).trans h.len⟩

theorem Prepared.frame {E : Finset ℕ} (h : Prepared m p L) (fr : SameOutside E m u)
    (a : 200 ∉ E) (b : 201 ∉ E) (c : 206 ∉ E) (d : 208 ∉ E) : Prepared u p L :=
  ⟨h.toArgs.frame fr a b, (fr _ c).trans h.start, (fr _ d).trans h.stop⟩

theorem descriptor_ok (high : 257 < p) (top : p + L ≤ w.hi) (args : Args m p L) :
    Pilot.B.DrawBlock w descriptorOps m descriptors (fun u => Prepared u p L) := by
  have hp : addressBits p ≤ (w.env 0).width := address_word (by omega)
  have hl : addressBits L ≤ (w.env 0).width := address_word (by omega)
  have hend : bits ((p : ℤ) + L) ≤ (w.env 0).width := by
    simpa only [Nat.cast_add] using address_word top
  constructor
  · simp [descriptorOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, args.base, args.len, hp, hl, hend]
    omega
  · simp [descriptorOps, writesIn, Named.Op.lower, Op.writeAddress, descriptors]
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    all_goals simp [descriptorOps, evalBlock, Named.Op.lower, Op.eval,
      Finsupp.update_apply, args.base, args.len]

theorem descriptor_runs (high : 257 < p) (top : p + L ≤ w.hi) (args : Args m p L) :
    Runs w (block descriptorOps) m 2 descriptors (fun u => Prepared u p L) :=
  (descriptor_ok high top args).runs

theorem header_ok (top : 258 + L ≤ w.hi) (len : m 0 = (L : ℤ)) :
    Pilot.B.DrawBlock w headerOps m arguments (fun u => Args u 258 L) := by
  have hl : addressBits L ≤ (w.env 0).width := address_word (by omega)
  have hb : bits (258 : ℤ) ≤ (w.env 0).width := address_word (i := 258) (by omega)
  have hz : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  constructor
  · simp [headerOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, len, hl, hb, hz]
    omega
  · simp [headerOps, writesIn, Named.Op.lower, Op.writeAddress, arguments]
  · constructor <;> simp [headerOps, evalBlock, Named.Op.lower, Op.eval,
      Finsupp.update_apply, len]

theorem header_runs (top : 258 + L ≤ w.hi) (len : m 0 = (L : ℤ)) :
    Runs w (block headerOps) m 3 arguments (fun u => Args u 258 L) :=
  (header_ok top len).runs

theorem cartridge_setup_runs (top : 258 + L ≤ w.hi) (len : m 0 = (L : ℤ)) :
    Runs w (.seq (block headerOps) (block descriptorOps)) m 5
      (arguments ∪ descriptors) (fun u => Prepared u 258 L) :=
  (header_runs top len).seq fun _ _ h => descriptor_runs (by decide) top h

theorem tape_subset_number (p L : ℕ) : tapeWrites p L ⊆ numberWrites p L :=
  Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _)
    (by decide : writerRegs ⊆ Draw.writes)) (Finset.Subset.refl _)

end CVPRelease.TapeRAM
