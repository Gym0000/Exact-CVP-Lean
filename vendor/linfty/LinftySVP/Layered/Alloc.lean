module

public import LinftySVP.Layered.Triple

@[expose] public section


/-!
# A runtime bump allocator
The break register owns the unused interval. Mark and release are charged register
copies. Release requires ownership of every intervening cell and preserves its bytes.
-/

noncomputable section
namespace LinftySVP.Layered
open Algorithm Structured Named Constructors.Resources

def Pool (brk lo hi : ℕ) : HProp := (brk ↦ₕ (lo : ℤ)) ∗ Junk lo (hi-lo) ∗ ⌜lo ≤ hi⌝

namespace Alloc

end Alloc

end LinftySVP.Layered
