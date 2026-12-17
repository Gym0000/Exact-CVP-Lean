import ExactCVP.ReleaseParityRowsClient

/-!
# Handoff in one enclosing program

The same program, time counter and memory are used for both returns.
The suffix after the hash is left for the resident match client.
-/

namespace CVPRelease.ParityRows

open LinftySVP.Algorithm (Memory addressBits bits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives (coinFree)
open Edge (TableAt FitsTable ExactRun)
open Split (IntTable)
open Pilot

open Spec (Coeff)
open CVP.Recombination (Draw)
open B.HashRAM (hashTicks)
open LabelMaterial (Returned)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

variable {W : Window} {P : Program} {t v z : State}
  {L H b p Q l r h j out u n k w : ℕ} {φ : Draw k n} {xs : List (Coeff n)}

theorem join_returns {a d i m : ℕ} {E F : Finset ℕ}
    (first : Returned W L P t v a i E) (second : Returned W L P v z d m F) :
    Returned W L P t z (a+d) (i+m) (E ∪ F) := by
  have pre : WritePrefix P t (i+m) (E ∪ F) := writePrefix_append first.result
    (writePrefix_mono first.writes Finset.subset_union_left)
    (writePrefix_mono second.writes Finset.subset_union_right)
  have x : Span W L P t v i := ⟨first.result, first.bounds, first.time⟩
  have y : Span W L P v z m := ⟨second.result, second.bounds, second.time⟩
  have path := x.join y
  exact ⟨path.run, by rw [second.pc, first.pc, Nat.add_assoc], second.live, path.prefix,
    path.time, pre, fun i hi y hy => pre.frame i hi y hy⟩

/-- The cost cap for the whole client. The extra key width only matters
for the hash prefix, and can always be obtained by enlarging the limit. -/
def clientCost (H L u n k w : ℕ) :=
  let a := (max H L).size
  (1 + 3*a + (width u n w + a + 3)^2) * (13 + u*(10*n + k*(14*n+22) + 18))

theorem client_cost_eq (H L u n k w : ℕ) :
    (window H u n w).unit L * clientTicks u n k = clientCost H L u n k w := by
  rw [MatVec.price_eq, client_rate]
  rfl

/-- A checked call boundary and a single deterministic return for both calls. -/
structure Handoff (H L w b p Q l r h j out : ℕ) (φ : Draw k n) (xs : List (Coeff n))
    (P : Program) (t v z : State) : Prop where
  convert : Returned (window H xs.length n w) L P t v 15 (ticks xs.length n)
    (writes (rowsBase p k n) xs.length n)
  prepared : Prepared b p Q l r h j out φ xs t.mem v.mem
  atHash : At P v.pc (hashProgram v.pc)
  hash : Returned (window H xs.length n w) L P v z 58 (hashTicks xs.length n k)
    (hashWrites l r xs.length)
  keyed : Keyed b p Q l r h j out φ xs z.mem
  both : Returned (window H xs.length n w) L P t z 73 (clientTicks xs.length n k)
    (clientWrites (rowsBase p k n) l r xs.length n)
  convertTime : v.time ≤ t.time + bitCost H L xs.length n w
  totalTime : z.time ≤ t.time + clientCost H L xs.length n k w
  preserved : ∀ i ≤ clientTicks xs.length n k, ∀ y ∈ (run P i t).support,
    DrawEntry b p Q l r h j out φ xs y.mem ∧
    (∀ a, 100 ≤ a → a ≤ 104 → y.mem a = t.mem a) ∧
    (∀ a, 201 ≤ a → a ≤ 213 → y.mem a = t.mem a)

theorem next_pc (d : DrawEntry b p Q l r h j out φ xs t.mem)
    (lo : 258 ≤ b) (sep : b+xs.length*n ≤ p) (hx : rowsBase p k n + xs.length*n ≤ l)
    (hl : l+xs.length ≤ r) (hr : r+xs.length ≤ H) (keys : 2^k ≤ H)
    (fit : FitsTable w xs.get) (live : t.halted = false)
    (code : At P t.pc (parityProgram t.pc))
    (after : At P (t.pc+15) (hashProgram (t.pc+15))) (limit : t.pc+73 ≤ L) :
    ∃ v z, Handoff H L w b p Q l r h j out φ xs P t v z := by
  have g := hash_layout (W := window H xs.length n w) (by omega : 258 ≤ p) hx hl hr keys
  obtain ⟨v, first, prep, time, pre⟩ := prepare_placed (H := H) (L := L) d lo sep
    (by omega) fit live code (by omega)
  have place : At P v.pc (hashProgram v.pc) := first.pc.symm ▸ after
  obtain ⟨_, path, done⟩ := prep.hash lo sep g
  have endPC : v.pc+58 ≤ L := by rw [first.pc]; omega
  obtain ⟨z, second, final⟩ := LabelMaterial.placed (post := Keyed b p Q l r h j out φ xs)
    path done first.live place endPC
  have both : Returned (window H xs.length n w) L P t z 73 (clientTicks xs.length n k)
      (clientWrites (rowsBase p k n) l r xs.length n) := join_returns first second
  refine ⟨v, z, first, prep, place, second, final, both, time,
    by rw [← client_cost_eq]; exact both.time, ?_⟩
  intro i hi y hy
  have high : 256 < rowsBase p k n := g.xHigh
  have reg (a : ℕ) (ha : 100 ≤ a) (hb : a ≤ 213) : y.mem a = t.mem a :=
    both.frame i hi y hy a (by rw [mem_clientWrites]; omega)
  refine ⟨?_, fun a ha hb => reg a ha (by omega), fun a ha hb => reg a (by omega) hb⟩
  by_cases early : i ≤ ticks xs.length n
  · exact (pre i early y hy).2
  · rw [show i = ticks xs.length n + (i-ticks xs.length n) by omega,
      LinftySVP.Algorithm.run_add, first.result, PMF.pure_bind] at hy
    unfold clientTicks at hi
    exact prep.resident.keep_hash lo sep g
      (second.frame _ (by omega) y hy)

theorem client_placed (d : DrawEntry b p Q l r h j out φ xs t.mem)
    (lo : 258 ≤ b) (sep : b+xs.length*n ≤ p) (hx : rowsBase p k n + xs.length*n ≤ l)
    (hl : l+xs.length ≤ r) (hr : r+xs.length ≤ H) (keys : 2^k ≤ H)
    (fit : FitsTable w xs.get) (live : t.halted = false)
    (code : At P t.pc (clientProgram t.pc)) (limit : t.pc+73 ≤ L) :
    ∃ v z, Handoff H L w b p Q l r h j out φ xs P t v z := by
  change At P t.pc (fragment ctl (.seq (lowered parityText) (lowered B.hashCode)) t.pc) at code
  exact next_pc d lo sep hx hl hr keys fit live code.first code.second limit

/-- The actual remaining text after the hash prefix of the resident matcher. -/
def afterHash : Text := .seq R.Input.bothSort (B.countThen B.emitCode)

theorem work_split : R.workText = .seq B.hashCode afterHash := rfl

/-- In any placement of the real resident worker following the parity code,
execution lands exactly at the first instruction of the sorting suffix.
Only the prefix through the hash is executed or charged in this theorem. -/
theorem work_prefix (d : DrawEntry b p Q l r h j out φ xs t.mem)
    (lo : 258 ≤ b) (sep : b+xs.length*n ≤ p) (hx : rowsBase p k n + xs.length*n ≤ l)
    (hl : l+xs.length ≤ r) (hr : r+xs.length ≤ H) (keys : 2^k ≤ H)
    (fit : FitsTable w xs.get) (live : t.halted = false)
    (code : At P t.pc (parityProgram t.pc))
    (worker : At P (t.pc+15) (fragment ctl (lowered R.workText) (t.pc+15)))
    (limit : t.pc+73 ≤ L) :
    ∃ v z, Handoff H L w b p Q l r h j out φ xs P t v z ∧
      At P v.pc (fragment ctl (lowered R.workText) v.pc) ∧
      At P z.pc (fragment ctl (lowered afterHash) z.pc) := by
  have whole := worker
  change At P (t.pc+15) (fragment ctl (.seq (lowered B.hashCode) (lowered afterHash))
    (t.pc+15)) at worker
  obtain ⟨v, z, done⟩ := next_pc d lo sep hx hl hr keys fit live code worker.first limit
  refine ⟨v, z, done, done.convert.pc.symm ▸ whole, ?_⟩
  rw [done.hash.pc, done.convert.pc]
  exact worker.second

#print axioms join_returns
#print axioms clientCost
#print axioms client_cost_eq
#print axioms next_pc
#print axioms client_placed
#print axioms afterHash
#print axioms work_prefix

end CVPRelease.ParityRows
