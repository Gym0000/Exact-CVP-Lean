import ExactCVP.ReleaseAttemptRuns

/-!
# Layout and destinations

The five instructions at entry cover the entire invalid case. A valid
proposal jumps to offset 5, reaches the Gaussian text at offset 18,
and compares the ticket at offset 129.
-/

namespace CVPRelease.Attempt

open LinftySVP.Algorithm hiding h
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SamplingABI
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open GaussRAM (direct relocate)

/-- The complete placed list with its 111-instruction subroutine left intact. -/
theorem text_image (base : ℕ) :
    fragment ctl (lowered text) base =
      [.sub 20 232 240, .jmpPos 20 (base+5), .const 242 0, .const 256 1, .jmpPos 256 (base+135),
       .add 243 231 240, .mul 211 243 223, .sub 211 211 222, .mul 211 211 211,
       .mul 212 230 223, .sub 212 212 222, .mul 212 212 212,
       .sub 211 211 212, .mul 211 211 221, .mul 212 223 223, .mul 212 212 220,
       .const 210 0, .add 210 234 210] ++
      (fragment ctl (lowered GaussRAM.text) (base+18) ++
       [.sub 21 20 241, .jmpPos 21 (base+134), .const 242 0, .const 256 1,
        .jmpPos 256 (base+135), .const 242 1]) := by
  change fragment ctl (.seq (lowered (block gateOps))
    (.ifPos 20 (lowered validText) (lowered rejectText))) base = _
  rw [fragment_seq, fragment_ifPos]
  change _ ++ (_ ++ fragment ctl (.seq (lowered prepareText)
    (.seq (lowered GaussRAM.text) (lowered finishText))) _) = _
  rw [fragment_seq, fragment_seq]
  rfl

/-- Every cell of the frame occurs as a destination, for every initial memory. -/
theorem writes_exact (base : ℕ) (m : Memory) :
    ((fragment ctl (lowered text) base).filterMap (writeTarget m)).toFinset = writes := by
  rw [text_image, List.filterMap_append, List.filterMap_append, List.toFinset_append,
    List.toFinset_append, GaussRAM.writes_exact]
  change [20, 242, 256, 243, 211, 211, 211, 212, 212, 212, 211, 211, 212, 212, 210, 210].toFinset ∪
    (GaussRAM.writes ∪ [21, 242, 256, 242].toFinset) = writes
  decide

/-- Direct arithmetic and jumps only, at every placement. -/
theorem direct_image (base : ℕ) : (fragment ctl (lowered text) base).all direct = true := by
  have mid : (fragment ctl (lowered GaussRAM.text) (base+18)).all direct = true := by
    rw [GaussRAM.image_at, List.all_eq_true]
    intro op hop
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hop
    exact GaussRAM.direct_relocate _ (List.all_eq_true.mp GaussRAM.image_direct _ hi)
  rw [text_image, List.all_append, List.all_append, mid]
  rfl

theorem call_placed {P : Program} {base : ℕ}
    (code : At P base (fragment ctl (lowered text) base)) :
    At P (base+18) (fragment ctl (lowered GaussRAM.text) (base+18)) := by
  rw [text_image] at code
  exact code.right.left

end CVPRelease.Attempt
