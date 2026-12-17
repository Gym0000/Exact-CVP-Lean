import ExactCVP.ReleaseLink
import ExactCVP.ReleaseClear
import ExactCVP.ReleaseAddress
import ExactCVP.ReleaseExportInterface
import ExactCVP.ReleaseExportTrial
import ExactCVP.ReleaseExportLower

/-!
# Charged export of a bounded raw reply

Use `run_export` at any placement of `code pc`, or `run_export_clear` for
`fullCode pc`. The status in register 224 certifies the length checks only.
`Returned.stores` and `Released.stores` recover the public output predicate
for every valid reply that fits. The corresponding `path` fields include
the actual pure run, live state, exact clock and write prefix.

The copy bill is linear in address overhead and guest space, plus one
signed comparison against the journal count. `Returned.exact_copy` separates
the two charges for each raw word. `Returned.amortized` uses the journal
potential available on return from the embedded guest. The boundary
theorem `no_uniform_copy_bound` explains why the standalone bound needs
to account for the count width when repetitions are unrestricted.

`linkedCode` composes the translated guest and both returning routines.
`linked_replies` transfers the success probability to the physical buffer.
-/

namespace CVPRelease.Export

open Guest
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

/-- Variant accepting the capacity in the machine's signed integer type. -/
theorem run_export_signed {P : Program} {s : State} {F out pc : ℕ} {capacity : ℤ}
    {g : Memory} {xs : List ℕ}
    (live : s.halted = false) (start : s.pc = pc) (pl : Placed P pc (code pc))
    (regs : Guest.Regs F xs.length s.mem) (im : Image F g xs s.mem)
    (dst : s.mem 216 = (out : ℤ)) (limit : s.mem 217 = capacity) (nonneg : 0 ≤ capacity)
    (low : 257 ≤ out) (room : (out : ℤ)+1+capacity ≤ F) :
    ∃ t, Returned P F out pc capacity.toNat g xs s t :=
  run_export live start pl regs im dst (limit.trans (Int.toNat_of_nonneg nonneg).symm)
    low (by omega)

/-- The header and tags are genuinely resident at the output address on
the same path as the register, image, write-prefix and time guarantees. -/
theorem export_stored {P : Program} {s : State} {F out pc cap : ℕ}
    {g : Memory} {xs : List ℕ} {reply : List Bool}
    (live : s.halted = false) (start : s.pc = pc) (pl : Placed P pc (code pc))
    (regs : Guest.Regs F xs.length s.mem) (im : Image F g xs s.mem)
    (dst : s.mem 216 = (out : ℤ)) (limit : s.mem 217 = (cap : ℤ))
    (low : 257 ≤ out) (room : out+1+cap ≤ F)
    (stored : Spec.Stores g reply) (fits : reply.length ≤ cap) :
    ∃ t, Returned P F out pc cap g xs s t ∧ t.mem 224 = 1 ∧
      Spec.Stores (view out t.mem) reply ∧ t.mem out = (reply.length : ℤ) ∧
      ∀ i : Fin reply.length, t.mem (out+1+i.val) = if reply[i] then 2 else 1 := by
  obtain ⟨t, r⟩ := run_export live start pl regs im dst limit low room
  obtain ⟨status, answer⟩ := r.stores stored fits
  exact ⟨t, r, status, answer, tags_of_stores answer⟩

end CVPRelease.Export
