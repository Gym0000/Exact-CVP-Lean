import ExactCVP.Base
import ExactCVP.EmitBounds
import ExactCVP.EmitInit
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

/-- A fixed RAM fragment for the successful branch of the bounded match.
Register 20 advances by two words for each pair in bucket and row order. -/
def emitCode : Text := .seq (block Emit.initOps) Emit.loopCode

theorem emit_clean : coinFree (lowered emitCode) = true := by rfl

theorem emit_size : (lowered emitCode).size = 48 := by rfl

/-- A capacity-sensitive version. It requires space only for the actual pairs
and returns the end pointer in scratch register 20. -/
theorem emit_run_tight {w : Window} {m : Memory} {u C h j out : ℕ} {f g : Fin u → ℕ}
    (sortedL : SortedAt m h C f) (sortedR : SortedAt m j C g)
    (num : m 204 = (C : ℤ)) (left : m 211 = (h : ℤ))
    (right : m 212 = (j : ℤ)) (dst : m 213 = (out : ℤ))
    (high : 256 < h) (sep : h+C+C+u ≤ j) (stopAt : j+C+C+u ≤ out)
    (endAt : out+2*cost C f g ≤ w.hi) :
    Runs w emitCode m
      (18*C + 11*(∑ c ∈ Finset.range C, (ids f c).length) + 10*cost C f g + 12)
      (temps ∪ rg out (2*cost C f g)) (Emit.Written out (pairs C f g)) := by
  have setup := Emit.init_run high sep stopAt (by omega : out ≤ w.hi)
    num left right dst sortedL sortedR
  have run : Runs w emitCode m
      (18*C + 11*Emit.scans f 0 C + 10*(Emit.remaining f g 0 C).length + 12)
      (Emit.area 36 out (Emit.remaining f g 0 C).length)
      (Emit.Written out (Emit.remaining f g 0 C)) := by
    apply Emit.prepare (s := 31)
      (b := 18*C + 11*Emit.scans f 0 C + 10*(Emit.remaining f g 0 C).length + 3)
      setup _ (by decide) (by omega)
    · rintro z _ ⟨ptr, count, idx, tabs⟩
      exact Emit.loop_run high sep stopAt
        (by rw [Emit.remaining_eq, Emit.pairs_length]; exact endAt)
        (Nat.zero_add C) ptr count (by simpa using idx) tabs
    · intro i hi
      rw [Finset.mem_Ico] at hi
      rw [Emit.area_mem]
      omega
  rw [Emit.remaining_eq, Emit.pairs_length, Emit.scans_eq] at run
  apply run.mono _ le_rfl (fun _ _ h => h)
  intro i hi
  rw [Emit.area_mem] at hi
  rw [Finset.mem_union, mem_temps, mem_rg]
  omega

/-- Successful bounded matching. No initial scratch values, control-cell
contents, execution witnesses, or separate counting lemmas are required. -/
theorem emit_run {w : Window} {m : Memory} {u C h j out : ℕ} {f g : Fin u → ℕ}
    (_hu : 0 < u) (_hC : 0 < C) (small : C ≤ u)
    (sortedL : SortedAt m h C f) (sortedR : SortedAt m j C g)
    (_size : m 202 = (u : ℤ)) (num : m 204 = (C : ℤ)) (left : m 211 = (h : ℤ))
    (right : m 212 = (j : ℤ)) (dst : m 213 = (out : ℤ))
    (high : 257 < h) (sep : h+C+C+u ≤ j) (stopAt : j+C+C+u < out)
    (endAt : out+2*u*u+2 ≤ w.hi) :
    Runs w emitCode m (29 * (u + cost C f g + 1))
      (temps ∪ rg out (2*cost C f g)) (fun z => PairsAt z out (pairs C f g)) := by
  have cap : out+2*cost C f g ≤ w.hi := by
    have := Emit.cost_le C f g
    rw [Nat.mul_assoc 2 u u] at endAt
    omega
  have run := emit_run_tight sortedL sortedR num left right dst (by omega) sep stopAt.le cap
  exact run.mono (Finset.Subset.refl _) (by have := Emit.total_ids_le C f; omega)
    (fun _ _ hz => hz.2)

end Pilot.B
