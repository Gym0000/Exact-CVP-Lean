module

public import RSA.Machine.Primitives.PrivateExponent
public import RSA.Machine.Primitives.Relocate
meta import LinftySVP.Layered.Impl.Parse

/-! The standalone ABI is three consecutive linfty natural fields. A cursor
on the relocated stream reads one field and leaves the suffix available. -/

public section

namespace RSA.Machine.Primitives
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl
open LinftySVP.Implementation.PacketParsing (StreamAt)
open FasterSVP.GDD26 (encNat encNat_length)
open Kit

@[expose] def startCursor : Ops :=
  [.const r[1] 259, .add r[1] r[0] r[1], .const r[4] 1, .const r[5] 2]

@[expose] def takeNatCode : Text := bankText% Parse.takeNat

theorem takeNatCode_eq : takeNatCode = Parse.takeNat := rfl

@[expose] def readField (dst : Fin 256) : Text :=
  .seq takeNatCode (block [.mul dst r[2] r[4]])

structure Cursor (m : Memory) (addr : ℕ) (xs : List Bool) : Prop where
  ptr : m 1 = addr
  one : m 4 = 1
  two : m 5 = 2
  stream : StreamAt m addr xs

/-- Consume an encoded natural, copy it into a caller register, and retain
the cursor, parser constants, and the actual representation of the suffix. -/
theorem readField_run (dst : Fin 256) (hd : 10 ≤ dst.val) {w : Window} {m : Memory}
    {addr v : ℕ} {tail : List Bool} (c : Cursor m addr (encNat v ++ tail))
    (above : 257 ≤ addr) (room : addr + (encNat v ++ tail).length ≤ w.hi)
    (word : v.size+1 ≤ (w.env 0).width) :
    Parse.Path w (insert dst.val Parse.natCells) (readField dst) m (12*v.size+9)
      (fun u => u dst.val = v ∧ Cursor u (addr+(encNat v).length) tail) := by
  obtain ⟨a, j, path, hj, frame, ptr, val⟩ :=
    Parse.nat_field c.ptr c.one c.two above room word (Nat.size_eq_bits_len v).le c.stream
  have a4 := (frame 4 (by decide)).trans c.one
  have dRoom := dst.isLt.trans_le (by omega : 256 ≤ w.hi)
  have one : bits (1 : ℤ) ≤ (w.env 0).width := Parse.addrWord w (n := 1) (by omega)
  have wv : addressBits v ≤ (w.env 0).width := by change v.size ≤ _; omega
  let copy : Ops := [.mul dst r[2] r[4]]
  have safe : safeBlock w copy a := by
    simp [copy, safeBlock, safeOp, Named.Op.lower, Parse.bankAddr, Op.instruction,
      operands, memoryAddresses, val, a4, one, wv, dRoom]
    omega
  have doneCopy : Steps w (block copy) a (a.update dst.val (v : ℤ)) 1 := by
    simpa [copy, evalBlock, Named.Op.lower, Parse.bankAddr, Op.eval, val, a4] using Steps.block copy safe
  have kept := (frame.mono (Finset.subset_insert dst.val Parse.natCells)).update
    (Finset.mem_insert_self ..) (v : ℤ)
  rw [Nat.size_eq_bits_len] at hj
  refine ⟨_, j+1, ?_, by omega, kept, by simp [Finsupp.update_apply], ?_, ?_, ?_, ?_⟩
  · rw [readField, takeNatCode_eq]; exact path.seq doneCopy
  · simpa [Finsupp.update_apply, show 1 ≠ dst.val by omega] using ptr
  · exact (kept 4 (by simp [Parse.natCells]; omega)).trans c.one
  · exact (kept 5 (by simp [Parse.natCells]; omega)).trans c.two
  · apply Parse.StreamAt.keep (StreamAt.suffix _ _ c.stream) kept
    intro i _; have := dst.isLt; simp [Parse.natCells]; omega

end RSA.Machine.Primitives
