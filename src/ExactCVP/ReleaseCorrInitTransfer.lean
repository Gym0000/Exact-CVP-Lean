import ExactCVP.ReleaseCorrInitHeader

/-! # The three concrete uses of the row loop -/

namespace CVPRelease.CorrInit

open LinftySVP.Algorithm (Program State Memory run bits space WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun RowAt Observed Log)
open Correction (count)

open LinftySVP.Algorithm (addressBits)

variable {W : Window} {m n N src dst : ℕ} {p : Config} {u : Memory} {x : Fin n → ℤ}

def transferLog (copy : Bool) (src dst : ℕ) (x : Fin n → ℤ) : Log :=
  [none, none, none, none] ++ rowLog copy src dst x

theorem transferLog_length (copy : Bool) (src dst : ℕ) (x : Fin n → ℤ) :
    (transferLog copy src dst x).length = replaceTicks n := by
  rw [transferLog, List.length_append, rowLog_length]
  rfl

theorem backup_exact (s : Space p m n N) (h : Registers p m n N u) :
    (∃ v, ExactRun (p.window m) backupText u v (replaceTicks 8) (rowWrites (p.desc N) 8) ∧
      RowAt v (p.desc N) (values p m n N)) ∧
    Observed backupText u (transferLog true 18 (p.desc N) (values p m n N)) := by
  let W := p.window m
  have high : 256 < W.hi := s.limit.1
  have lim : p.moveBase ≤ W.hi := s.limit.2.1
  have bound := s.bounds
  have r : Region W true 18 (p.desc N) 8 :=
    ⟨by omega, by omega, by omega, fun _ i => by rw [mem_rowWrites]; omega⟩
  have base : addressBits p.base ≤ (W.env 0).width :=
    address_word (i := p.base) (by unfold Config.desc at bound; omega)
  have num : addressBits N ≤ (W.env 0).width :=
    address_word (i := N) (by unfold Config.desc at bound; omega)
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have eight : bits (8 : ℤ) ≤ (W.env 0).width := address_word (i := 8) (by omega)
  have src : bits (18 : ℤ) ≤ (W.env 0).width := address_word (i := 18) (by omega)
  have safe : safeBlock W backupOps u := by
    simp [backupOps, safeBlock, safeOp, LinftySVP.Algorithm.Structured.Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, h.header.table, h.header.length]
    omega
  have writes : writesIn scratch backupOps u := by
    simp [backupOps, writesIn, LinftySVP.Algorithm.Structured.Named.Op.lower, Op.writeAddress, mem_scratch]
  refine transfer_exact r (ExactRun.ofBlock _ safe writes) ?_
    (Observed.ops _ (by simp [backupOps, LinftySVP.Algorithm.Structured.Named.Op.lower]) rfl) h.row s.fits
  constructor <;> simp [backupOps, evalBlock, LinftySVP.Algorithm.Structured.Named.Op.lower, Op.eval,
    Finsupp.update_apply, h.header.table, h.header.length, Config.desc]

theorem fill_exact (lo : 256 < dst) (hi : dst+n ≤ W.hi)
    (cols : u 19 = ↑n) (ptr : u 25 = ↑dst) :
    (∃ v, ExactRun W fillText u v (replaceTicks n) (rowWrites dst n) ∧
      RowAt v dst (0 : Fin n → ℤ)) ∧
    Observed fillText u (transferLog false 0 dst (0 : Fin n → ℤ)) := by
  have r : Region W false 0 dst n := ⟨lo, hi, by omega, by simp⟩
  have dim : addressBits n ≤ (W.env 0).width := address_word (i := n) (by omega)
  have dest : addressBits dst ≤ (W.env 0).width := address_word (i := dst) (by omega)
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have zero : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have safe : safeBlock W fillOps u := by
    simp [fillOps, safeBlock, safeOp, LinftySVP.Algorithm.Structured.Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, cols, ptr]
    omega
  have writes : writesIn scratch fillOps u := by
    simp [fillOps, writesIn, LinftySVP.Algorithm.Structured.Named.Op.lower, Op.writeAddress, mem_scratch]
  refine transfer_exact r (ExactRun.ofBlock _ safe writes) ?_
    (Observed.ops _ (by simp [fillOps, LinftySVP.Algorithm.Structured.Named.Op.lower]) rfl) (fun _ => rfl) (fun _ => zero)
  constructor <;> simp [fillOps, evalBlock, LinftySVP.Algorithm.Structured.Named.Op.lower, Op.eval,
    Finsupp.update_apply, cols, ptr]

theorem copy_exact (r : Region W true src dst n) (cols : u 19 = ↑n)
    (ptr : u 24 = ↑dst) (fromAddr : u 108 = ↑src) (data : RowAt u src x)
    (fit : ∀ i, bits (x i) ≤ (W.env 0).width) :
    (∃ v, ExactRun W replaceText u v (replaceTicks n) (rowWrites dst n) ∧ RowAt v dst x) ∧
    Observed replaceText u (transferLog true src dst x) := by
  have lo := r.high
  have hi := r.endDst
  have hs := r.endSrc
  have dim : addressBits n ≤ (W.env 0).width := address_word (i := n) (by omega)
  have dest : addressBits dst ≤ (W.env 0).width := address_word (i := dst) (by omega)
  have start : addressBits src ≤ (W.env 0).width := address_word (i := src) (by omega)
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W replaceOps u := by
    simp [replaceOps, safeBlock, safeOp, LinftySVP.Algorithm.Structured.Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, cols, ptr, fromAddr]
    omega
  have writes : writesIn scratch replaceOps u := by
    simp [replaceOps, writesIn, LinftySVP.Algorithm.Structured.Named.Op.lower, Op.writeAddress, mem_scratch]
  refine transfer_exact r (ExactRun.ofBlock _ safe writes) ?_
    (Observed.ops _ (by simp [replaceOps, LinftySVP.Algorithm.Structured.Named.Op.lower]) rfl) data fit
  constructor <;> simp [replaceOps, evalBlock, LinftySVP.Algorithm.Structured.Named.Op.lower, Op.eval,
    Finsupp.update_apply, cols, ptr, fromAddr]

#print axioms backup_exact
#print axioms fill_exact
#print axioms copy_exact

end CVPRelease.CorrInit
