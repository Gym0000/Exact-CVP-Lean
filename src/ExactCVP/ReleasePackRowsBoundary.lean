import ExactCVP.ReleasePackRowsBounds
import ExactCVP.ReleasePackRowsDistinct

/-!
# Empty dimensions, zero magnitude width and empty tables

These are specializations of the same machine execution. In particular
the dimension and the exponent are still fetched for an empty input.
-/

namespace CVPRelease.PackRows

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)

variable {W : Window} {m : Memory} {src dst u d w : ℕ}

theorem key_empty (w : ℕ) (x : Fin 0 → ℤ) : key w x = 0 := rfl

/-- Width zero forces every coordinate to be zero. Each biased digit
is one, so the key is a string of exactly d ones. -/
theorem key_zero_width {x : Fin d → ℤ} (hx : Edge.Fits 0 x) : key 0 x = 2^d - 1 := by
  have pref : ∀ n ≤ d, accum 0 x n + 1 = 2^n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      let i : Fin d := ⟨n, hn⟩
      have h := fits_iff.mp (hx i)
      rw [pow_zero, abs_lt] at h
      have zero : x i = 0 := by omega
      have prev := ih (by omega)
      change accum 0 x (i.val+1) + 1 = _
      rw [accum_step, zero, pow_succ]
      change accum 0 x n * 2 + 1 + 1 = _
      omega
  unfold key
  have := pref d le_rfl
  omega

/-- At d = 0 there is a real zero store per row and the pass count is zero. -/
theorem emptyRows_run (lay : Layout W src dst u 0) (args : Args m src dst u 0 w)
    (wide : w+2 ≤ (W.env 0).width) :
    Runs W packRows m (15 + 6*w + 13*u) (packWrites dst u)
      (fun v => Preserved src dst u 0 m v ∧ Ready v dst u 0 w ∧ v 206 = 0 ∧
        ∀ i : Fin u, v (dst+i.val) = 0) := by
  have width : wordWidth w 0 ≤ (W.env 0).width := by simpa [wordWidth, keyBits] using wide
  have ticks : packTicks u 0 w = 15 + 6*w + 13*u := by rw [(pack_rate ..).1]; ring
  rw [← ticks]
  apply (pack_from_memory lay args (by simp) width).result
  intro v _ h
  exact ⟨h.saved, h.ready, by simpa [keyBits] using h.ready.count,
    fun i => by simpa [keys, key_empty] using h.keysAt i⟩

/-- No source or output words are required when u = 0. A valid descriptor
is still returned even when d itself exceeds the address space. -/
theorem noRows_run (lay : Layout W src dst 0 d) (args : Args m src dst 0 d w)
    (wide : wordWidth w d ≤ (W.env 0).width) :
    Runs W packRows m (15 + 6*w) (packWrites dst 0)
      (fun v => Ready v dst 0 d w ∧ ∀ a, 256 < a → v a = m a) := by
  have ticks : packTicks 0 d w = 15 + 6*w := by rw [(pack_rate ..).1]; simp
  rw [← ticks]
  apply (pack_from_memory lay args (by simp) wide).result
  intro v _ h
  exact ⟨h.ready, fun a ha => h.saved.unused a ha (by simp)⟩

theorem zeroWidth_run {X : IntTable u d} (lay : Layout W src dst u d)
    (input : Input src dst 0 X m) (hx : Edge.FitsTable 0 X)
    (wide : d+2 ≤ (W.env 0).width) :
    Runs W packRows m (15 + u*(9*d+13)) (packWrites dst u)
      (fun v => Preserved src dst u d m v ∧ v 21 = 1 ∧ v 22 = 2 ∧ v 206 = (d : ℤ) ∧
        ∀ i : Fin u, v (dst+i.val) = ((2^d-1 : ℕ) : ℤ)) := by
  have width : wordWidth 0 d ≤ (W.env 0).width := by simpa [wordWidth, keyBits] using wide
  have ticks : packTicks u d 0 = 15 + u*(9*d+13) := by rw [(pack_rate ..).1]
  rw [← ticks]
  apply (pack_run lay input hx width).result
  intro v _ h
  refine ⟨h.saved, h.ready.bias, h.ready.base, by simpa [keyBits] using h.ready.count, ?_⟩
  intro i
  rw [h.keysAt i, keys, key_zero_width (hx i)]

#print axioms key_zero_width
#print axioms emptyRows_run
#print axioms noRows_run
#print axioms zeroWidth_run

end CVPRelease.PackRows
