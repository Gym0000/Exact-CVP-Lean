import ExactCVP.ReleaseSafeStartFixed

/-!
# Coexistence with the relocated tagged tape

A nonempty row forces at least ten bits. With no rows and independent
columns both dimensions vanish, and the four bits lie between register
banks. In both cases the tape survives even the concrete solver prologues.
The high integer table and the zero tail need no shape condition at all.
-/

namespace CVPRelease.SafeStart

open LinftySVP.Algorithm (Program State Memory Instr bits addressBits run loadBits init execute
  WellFormed space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib (WordsAt PrefixIn rg)
open RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule)
open Spec (Basis cvpBits)

variable {m n k j i : ℕ} {P : Program} {s x y z v : State} {B : Basis m n}
  {t : Fin m → ℚ} {c : Schedule} {yes no : Text}

theorem shape_of_independent (h : LinearIndependent ℚ B.col) : 0 < m ∨ n = 0 := by
  have nm : n ≤ m := by
    simpa only [Module.finrank_pi, Fintype.card_fin] using h.fintype_card_le_finrank
  omega

theorem tape_length (B : Basis m n) (t : Fin m → ℚ) (shape : 0 < m ∨ n = 0) :
    (cvpBits B t).length = 4 ∨ 10 ≤ (cvpBits B t).length := by
  by_cases rows : 0 < m
  · have := Wire.cvpBits_length_lower B t
    omega
  · obtain rfl : m = 0 := by omega
    obtain rfl : n = 0 := by omega
    left
    rw [Wire.cvpBits_zero_rows_length]
    rfl

theorem tape_away {L p : ℕ} (len : L = 4 ∨ 10 ≤ L)
    (lo : CVPBase.RAM.Relocate.base L - 1 ≤ p) (hi : p < CVPBase.RAM.Relocate.base L + L) :
    p ∉ gateWrites ∧ p ∉ insert ctl armWrites := by
  simp only [gateWrites, publishWrites, Branch.writes, armWrites, Finset.mem_union, mem_rg,
    Finset.mem_insert, Finset.mem_singleton, show ctl = 256 from rfl]
  unfold CVPBase.RAM.Relocate.base at lo hi
  omega

theorem tape_keep {xs : List Bool} {u r : Memory} {E : Finset ℕ}
    (h : CVPBase.RAM.Relocate.Saved xs u) (len : xs.length = 4 ∨ 10 ≤ xs.length)
    (fr : SameOutside E u r) (sub : E ⊆ gateWrites ∪ insert ctl armWrites) :
    CVPBase.RAM.Relocate.Saved xs r := by
  have keep (p : ℕ) (lo : CVPBase.RAM.Relocate.base xs.length - 1 ≤ p)
      (hi : p < CVPBase.RAM.Relocate.base xs.length + xs.length) : r p = u p := by
    apply fr
    intro outside
    have away := tape_away len lo hi
    exact (Finset.mem_union.mp (sub outside)).elim away.1 away.2
  exact ⟨(keep _ le_rfl (by omega)).trans h.header,
    fun i => (keep _ (by omega) (by omega)).trans (h.tag i)⟩

/-- No intervening overwrite of the protected input between parser return
and the selected entry. This includes transient branch and compiler writes. -/
theorem Stages.tape_at (h : Stages P s x y z c B t yes no j) (shape : 0 < m ∨ n = 0)
    (hi : i ≤ tailTicks c n (Input.fields B t).length) (hv : v ∈ (run P i x).support) :
    CVPBase.RAM.Relocate.Saved (cvpBits B t) v.mem := by
  let a₁ := moveTicks (Input.fields B t).length
  by_cases early : i ≤ a₁
  · exact h.move.tape h.original.saved early hv
  · rw [show i = a₁ + (i-a₁) by omega, Input.continue_run h.move.span.run] at hv
    change i ≤ a₁ + gateTicks c n at hi
    exact tape_keep h.tape (tape_length B t shape)
      (h.dispatch.writes.frame (i-a₁) (by omega) v hv) Finset.subset_union_left

theorem Entry.saved (h : Entry P s z c B t yes no k) (shape : 0 < m ∨ n = 0) :
    CVPBase.RAM.Relocate.Saved (cvpBits B t) z.mem := by
  obtain ⟨_, _, _, _, path⟩ := h.stages
  exact path.tape_at shape le_rfl (by rw [path.span.run]; simp)

theorem Finished.saved (h : Finished P c B t k z v) (shape : 0 < m ∨ n = 0) :
    CVPBase.RAM.Relocate.Saved (cvpBits B t) v.mem :=
  tape_keep (h.entry.saved shape) (tape_length B t shape) h.arm.frame Finset.subset_union_right

/-- Both the original bits and the decoded integers can be read back from
the final state via its recorded length, address and field count. -/
theorem Finished.readback (h : Finished P c B t k z v) (shape : 0 < m ∨ n = 0) :
    CVPBase.RAM.Relocate.observe (CVPBase.RAM.Relocate.base (v.mem 205).toNat) v.mem =
      cvpBits B t ∧
    (List.ofFn fun r : Fin (v.mem 207).toNat => v.mem ((v.mem 203).toNat + r.val)) =
      Input.fields B t := by
  rw [h.ready.length, Int.toNat_natCast]
  exact ⟨(h.saved shape).read, h.ready.observe⟩

end CVPRelease.SafeStart

#print axioms CVPRelease.SafeStart.Stages.tape_at
#print axioms CVPRelease.SafeStart.Entry.saved
#print axioms CVPRelease.SafeStart.Finished.readback
