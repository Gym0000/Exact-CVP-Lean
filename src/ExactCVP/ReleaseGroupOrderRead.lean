import ExactCVP.ReleaseGroupOrderScatter

/-! # Three bounded lookups and the chronological test -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.GroupOrder
open Slots (home)
open StableLast (Area lastIDs)

variable {w : Window} {u src dst tab stop out b k : ℕ} {f : Fin u → ℕ}
variable {m v z : Memory} {i : Fin u} {xs ys : List (Fin u)}

/-- Registers 24, 25 and 26 receive the start, inclusive end and
greatest original ID of the group of the input index. -/
def fetchOps : Ops :=
  [.add r[24] r[207] r[20], .load r[24] r[24],
   .add r[25] r[208] r[24], .load r[25] r[25],
   .add r[26] r[201] r[25], .load r[26] r[26]]

def compareOps : Ops :=
  [.add r[27] r[20] r[23], .sub r[27] r[27] r[26],
   .add r[25] r[25] r[23], .sub r[25] r[25] r[24]]

def probe : Text := .seq (block fetchOps) (block compareOps)

theorem fetch_run (lay : Layout w src dst tab stop out u b)
    (data : Resident src dst tab stop out b f m) (ends : Ends stop f m)
    (idx : m 20 = (i.val : ℤ)) :
    Runs w (block fetchOps) m 6 Radix.auxRegs
      (fun v => v 24 = (home f i : ℤ) ∧ v 25 = (finalOffset f i : ℤ) ∧
        v 26 = ((representative f i).val : ℤ)) := by
  have room := lay.scratch.room
  have dh := lay.base.buffers.work.high
  have de := lay.base.buffers.work.bound
  have th := lay.space.high
  have te := lay.space.bound
  have sh := lay.scratch.high
  have se := lay.scratch.bound
  have lt := Slots.home_lt f i
  have en := offset_lt f i
  have tp : ((tab : ℤ) + (i.val : ℤ)).toNat = tab+i.val := by omega
  have sp : ((stop : ℤ) + (home f i : ℤ)).toNat = stop+home f i := by omega
  have dp : ((dst : ℤ) + (finalOffset f i : ℤ)).toNat = dst+finalOffset f i := by omega
  have nt (a : ℕ) (ha : a ≤ 256) : tab+i.val ≠ a := by omega
  have ns (a : ℕ) (ha : a ≤ 256) : stop+home f i ≠ a := by omega
  have nd (a : ℕ) (ha : a ≤ 256) : dst+finalOffset f i ≠ a := by omega
  have wt : addressBits tab ≤ (w.env 0).width := address_word (by omega)
  have ws : addressBits stop ≤ (w.env 0).width := address_word (by omega)
  have wd : addressBits dst ≤ (w.env 0).width := address_word (by omega)
  have wi : addressBits i.val ≤ (w.env 0).width := address_word (by omega)
  have wh : addressBits (home f i) ≤ (w.env 0).width := address_word (w := w) (i := home f i) (by omega)
  have we : addressBits (finalOffset f i) ≤ (w.env 0).width := address_word (w := w) (i := finalOffset f i) (by omega)
  have wr : addressBits (representative f i).val ≤ (w.env 0).width := address_word (w := w) (i := (representative f i).val) (by omega)
  have wtp := plus_width (w := w) (x := tab) (y := i.val) (by omega)
  have wsp := plus_width (w := w) (x := stop) (y := home f i) (by omega)
  have wdp := plus_width (w := w) (x := dst) (y := finalOffset f i) (by omega)
  have base := data.sorted.saved.args.dest
  apply Runs.block
  · simp [fetchOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, base, data.table, data.scratch, idx, dp, tp, sp, nd, nt, ns,
      data.stored i, ends i, data.last i, wd, wt, ws, wi, wh, we, wr, wdp, wtp, wsp]
    omega
  · simp [fetchOps, writesIn, Named.Op.lower, Op.writeAddress, Radix.auxRegs]
  · simp [fetchOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, base, data.table,
      data.scratch, idx, dp, tp, sp, nd, nt, ns, data.stored i, ends i, data.last i]

theorem compare_run (hu : u ≤ w.hi) (room : 256 < w.hi) (idx : m 20 = (i.val : ℤ))
    (one : m 23 = 1) (start : m 24 = (home f i : ℤ)) (last : m 25 = (finalOffset f i : ℤ))
    (rep : m 26 = ((representative f i).val : ℤ)) :
    Runs w (block compareOps) m 4 Radix.auxRegs
      (fun v => v 24 = (home f i : ℤ) ∧ v 25 = (Slots.multiplicity f (f i) : ℤ) ∧
        v 27 = test f i) := by
  have lt := Slots.home_lt f i
  have en := offset_lt f i
  have wi : addressBits i.val ≤ (w.env 0).width := address_word (w := w) (i := i.val) (by omega)
  have wh : addressBits (home f i) ≤ (w.env 0).width := address_word (w := w) (i := home f i) (by omega)
  have we : addressBits (finalOffset f i) ≤ (w.env 0).width := address_word (w := w) (i := finalOffset f i) (by omega)
  have wr : addressBits (representative f i).val ≤ (w.env 0).width := address_word (w := w) (i := (representative f i).val) (by omega)
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have wj : bits ((i.val : ℤ)+1) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := i.val+1) (by omega)
  have wf : bits ((finalOffset f i : ℤ)+1) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := finalOffset f i+1) (by omega)
  have count : (finalOffset f i : ℤ) + 1 - home f i = (Slots.multiplicity f (f i) : ℤ) := by
    have := offset_succ f i
    omega
  apply Runs.block
  · simp [compareOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, idx, one, start, last, rep, wi, wh, we, wr, w1, wj, wf]
    omega
  · simp [compareOps, writesIn, Named.Op.lower, Op.writeAddress, Radix.auxRegs]
  · simp [compareOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, idx, one, start,
      last, rep, count, test]

theorem probe_run (lay : Layout w src dst tab stop out u b)
    (data : Resident src dst tab stop out b f m) (ends : Ends stop f m)
    (idx : m 20 = (i.val : ℤ)) (one : m 23 = 1) :
    Runs w probe m 10 Radix.auxRegs
      (fun v => v 24 = (home f i : ℤ) ∧ v 25 = (Slots.multiplicity f (f i) : ℤ) ∧
        v 27 = test f i) := by
  apply (fetch_run lay data ends idx).seq_same (j := 4)
  rintro v fr ⟨start,last,rep⟩
  exact compare_run lay.scratch.count lay.scratch.room ((fr _ (by simp [Radix.auxRegs])).trans idx)
    ((fr _ (by simp [Radix.auxRegs])).trans one) start last rep

#print axioms probe
#print axioms probe_run

end CVPRelease.GroupOrder
