import ExactCVP.Base
import ExactCVP.ReleaseDrawBridge

/-!
# Streaming a tagged bit buffer into one random scalar

The calling convention of `packText` uses read-only argument registers 200
(source) and 201 (width) and result register 20. See `pack_exact` for the exact
clock and prefix certificate, `pack_placed` for physical program placement, and
`pack_after_writer` and `pack_marginal` for composition with a random writer.

`Bounds` separates address capacity, disjointness, and scalar width. In
particular, `tightWindow` needs space for only the input above the source base.
-/

namespace CVPRelease.Draw

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {w : Window} {m : Memory} {src N : ℕ}

/-- The reader as a library call on the writer's vector. The result is the
natural number represented by the bits in increasing address order. -/
theorem draw_runs (x : Fin N → Bool) (b : Bounds w src N)
    (base : m 200 = (src : ℤ)) (len : m 201 = (N : ℤ))
    (data : Pilot.B.Tagged m src (List.ofFn x)) :
    Runs w packText m (ticks N) writes (fun u =>
      OutputAt u src (List.ofFn x) ∧ (u 20).toNat = Pilot.B.pack (List.ofFn x) ∧
      bits (u 20) ≤ N) := by
  have bound : Bounds w src (List.ofFn x).length := by rwa [List.length_ofFn]
  have path := pack_runs bound (InputAt.ofFn base len data)
  rw [List.length_ofFn] at path
  exact path.result fun _ _ out => ⟨out, out.nat, by simpa using out.width⟩

/-- A caller can prepare the arguments by any certified text. Its writes are
accounted for separately, and the continuation gets the full composed frame. -/
theorem draw_with_setup {prepare next : Text} {a k : ℕ} {E F : Finset ℕ}
    {post : Memory → Prop} {x : Fin N → Bool} (b : Bounds w src N)
    (init : Runs w prepare m a E (fun v => InputAt v src (List.ofFn x)))
    (cont : ∀ u, SameOutside (E ∪ writes) m u → OutputAt u src (List.ofFn x) →
      Runs w next u k F post) :
    Runs w (.seq (.seq prepare packText) next) m (a + ticks N + k)
      ((E ∪ writes) ∪ F) post := by
  have reader (v : Memory) (_ : SameOutside E m v) (h : InputAt v src (List.ofFn x)) :
      Runs w packText v (ticks N) writes (fun u => OutputAt u src (List.ofFn x)) := by
    have bound : Bounds w src (List.ofFn x).length := by rwa [List.length_ofFn]
    simpa only [List.length_ofFn] using pack_runs bound h
  exact (init.seq reader).seq cont

/-- A concrete capacity witness with the source as the first buffer address. -/
def tightWindow (src N : ℕ) (hs : 257 < src) : Window :=
  ⟨src, src + N, N, hs⟩

theorem tight_bounds (src N : ℕ) (hs : 257 < src) :
    Bounds (tightWindow src N hs) src N :=
  Bounds.of_high (by omega) le_rfl le_rfl

/-- At a fixed source, address width grows at most logarithmically in N.
This estimate never refers to the numeric output or the ticket count. -/
theorem tight_address_bits (src N : ℕ) (hs : 257 < src) :
    addressBits (tightWindow src N hs).hi ≤ max (addressBits src) (addressBits N) + 1 := by
  let A := max (addressBits src) (addressBits N)
  have hsrc : src < 2 ^ A := Nat.size_le.mp (le_max_left (addressBits src) (addressBits N))
  have hn : N < 2 ^ A := Nat.size_le.mp (le_max_right (addressBits src) (addressBits N))
  apply Nat.size_le.mpr
  change src + N < 2 ^ (A + 1)
  rw [pow_succ]
  omega

end CVPRelease.Draw
