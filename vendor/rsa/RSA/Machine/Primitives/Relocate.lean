module

public import RSA.Machine.Primitives.Literal
public import LinftySVP.Layered.Impl.Parse
meta import LinftySVP.Layered.Impl.Parse

/-! The linfty bootstrap saves the part of the input occupying the register
bank before it starts a loop. Its three generic subcontracts also apply to
the RSA triple: both encodings start with the marker of a positive natural. -/

public section

namespace RSA.Machine.Primitives
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl
open LinftySVP.Implementation.PacketParsing (StreamAt tag)
open Kit

set_option maxRecDepth 4096 in
@[expose] def relocateCode : Text := bankText% Parse.relocate

set_option maxRecDepth 4096 in
theorem relocateCode_eq : relocateCode = Parse.relocate := rfl

private theorem load_word {w : Window} (room : 256 < w.hi) (x : List Bool)
    {i : ℕ} (pos : i ≠ 0) : bits (loadBits x i) ≤ (w.env 0).width := by
  by_cases inBuf : i ≤ x.length
  · let j : Fin x.length := ⟨i-1, by omega⟩
    have addr : 1+j.val = i := by dsimp [j]; omega
    have byte := loadBits_bit x j
    rw [addr] at byte
    rw [byte]
    apply Parse.absWord (B := 2) _ (Parse.wordTwo room)
    split <;> decide
  · have empty : i ∉ (loadBits x).support :=
      fun hi => inBuf (Nat.lt_succ_iff.mp (Finset.mem_range.mp (loadBits_support_subset x hi)))
    rw [Finsupp.notMem_support_iff.mp empty]
    exact Nat.zero_le _

/-- The length header survives; the relocated stream can cross the old cell
256 at any input length. The first marker, at address 1, doubles as scratch. -/
theorem relocate_input {w : Window} (x : List Bool) (firstTag : loadBits x 1 = 2)
    (room : Parse.copyBase x.length + max 256 x.length + 1 ≤ w.hi) :
    ∃ u k, Steps w relocateCode (loadBits x) u k ∧ k ≤ 800 + 8*x.length ∧
      u 0 = x.length ∧ StreamAt u (Parse.copyBase x.length + 1) x := by
  let S := x.length
  let m := loadBits x
  change Parse.copyBase S + max 256 S + 1 ≤ w.hi at room
  have base : Parse.copyBase S = 258 + S := rfl
  have bankRoom : 256 < w.hi := by omega
  obtain ⟨s, k, save, hk, fs, head, saved, low⟩ :=
    Parse.save_regs room (loadBits_header x) Parse.savedRegs
      (fun r hr => (Parse.savedRegs_mem r).mp hr)
      (fun r hr => load_word bankRoom x (by have := (Parse.savedRegs_mem r).mp hr; omega))
      Parse.savedRegs_distinct
  have word256 : bits (s 256) ≤ (w.env 0).width := by
    rw [low 256 (by decide) (by decide)]
    exact load_word bankRoom x (by decide)
  obtain ⟨v, l, setup, hl, fv, vh, regs, at1, at256⟩ := Parse.setup_copy room head word256
  have source (i : ℕ) (hi : i < S-256) : v (257+i) = m (257+i) := by
    rw [fv _ (by simp [Parse.setupCells, Parse.bankCells, base]; omega)]
    apply fs
    simp only [Finset.mem_union, Finset.mem_singleton, List.mem_toFinset, List.mem_map, not_or]
    refine ⟨by omega, ?_⟩
    rintro ⟨r, _, eq⟩
    have := r.isLt
    omega
  obtain ⟨z, j, tail, hj, fz, zh, copied⟩ := Parse.tail_copy room regs
    (fun i hi => by rw [source i hi]; exact load_word bankRoom x (by omega))
  have count : Parse.savedRegs.length = 254 := by simp [Parse.savedRegs]
  rw [relocateCode_eq]
  refine ⟨z, _, save.seq (setup.seq tail), by change k+(l+j) ≤ 800+8*S; omega,
    zh.trans vh, ?_⟩
  intro i
  let d := 1 + i.val
  have dpos : 0 < d := by dsimp [d]; omega
  have dS : d ≤ S := by have := i.isLt; dsimp [S, d]; omega
  rw [Nat.add_assoc]
  apply Eq.trans _ (loadBits_bit x i)
  change z (Parse.copyBase S+d) = m d
  by_cases high : 257 ≤ d
  · have inTail : d-257 < S-256 := by omega
    have eq : 257+(d-257) = d := by omega
    simpa only [Nat.add_assoc, eq] using ((copied _ inTail).trans (source _ inTail))
  · rw [fz _ (by simp [Parse.copyFootprint, Parse.bankCells]; omega)]
    by_cases first : d = 1
    · rw [first, at1]; exact firstTag.symm
    by_cases control : d = 256
    · rw [control, at256, low 256 (by decide) (by decide)]
    · let r : Fin 256 := ⟨d, by omega⟩
      rw [fv _ (by simp [Parse.setupCells, Parse.bankCells]; omega)]
      exact saved r ((Parse.savedRegs_mem r).mpr (by change 2 ≤ d; omega))

end RSA.Machine.Primitives
