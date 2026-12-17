import ExactCVP.ReleaseSparsePairsCost

/-! # Addresses and values at the physical load and store ticks in the whole search -/

namespace CVPRelease.SparsePairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog)
open Chunks (indirect)

variable {W : Window} {s a b : LinftySVP.Algorithm.Memory} {D : Bases} {u v m n w : ℕ}
  {X : IntTable u n} {Y : IntTable v n} {h : Coeff n}

variable {P : LinftySVP.Algorithm.Program} {start : LinftySVP.Algorithm.State}
  {M : IntTable m n} {t : Fin m → ℤ} {k : ℕ}

/-- The observation refers to the instruction fetched at the current PC of
every state supported by this prefix of the caller program. -/
def Transfer (P : LinftySVP.Algorithm.Program) (start : LinftySVP.Algorithm.State)
    (tick : ℕ) (event : Chunks.Access) : Prop :=
  ∀ b ∈ (LinftySVP.Algorithm.run P tick start).support, indirect b.mem P[b.pc]? = some event

theorem transfer_of_log {l : Log} {event : Chunks.Access}
    (trace : Chunks.Follows P start l) (slot : l[k]? = some (some event)) :
    Transfer P start k event := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp slot
  exact fun b hb => (trace k lt b hb).trans eq

/-- The initial five operations are followed by one test per word. Body
offsets 13, 14, 15 are loads and offset 18 is the single store. -/
def tick (i a : ℕ) := 5 + (i*25 + 1 + a)

theorem pair_slot (D : Bases) (X : IntTable u n) (Y : IntTable v n) (h : Coeff n)
    (i : Fin (u*v*n)) (a : ℕ) (ha : a < 22) :
    (pairLog D X Y h)[tick i.val a]? =
      (sumLog D X Y h i ++ putLog (D.sums+i.val) (flat (rows X Y h) i))[a]? := by
  let f := roundLog D.sums (flat (rows X Y h)) (sumLog D X Y h)
  have len (j : Fin (u*v*n)) : (f j).length = 22 := rfl
  rw [pairLog, writerLog, tick, List.getElem?_append_right (by simp)]
  rw [List.length_replicate, Nat.add_sub_cancel_left]
  have e := ScoreRAM.loop_tick len ha (u*v*n) le_rfl i
  rw [e]
  unfold f roundLog
  rw [show (i.rev.castLE (le_refl (u*v*n))).rev = i from Fin.rev_rev i]

/-- The program reads the original X, Y and shift words and writes their
signed sum. The slots are specified inside the composed search, before
selection, for every valid flat index and arbitrary placement. -/
theorem word_transfers (lay : Layout W D m n u v) (input : Input D M t X Y h start.mem)
    (fit : Bounds w k M t X Y h) (wide : ScoreRAM.scoreWidth k m n + 1 ≤ (W.env 0).width)
    (live : start.halted = false) (code : At P start.pc (searchProgram start.pc))
    (i : Fin (u*v*n)) :
    let x := D.x+i.divNat.divNat.val*n+i.modNat.val
    let y := D.y+i.divNat.modNat.val*n+i.modNat.val
    let z := D.shift+i.modNat.val
    Transfer P start (tick i.val 13) (.read x (start.mem x)) ∧
    Transfer P start (tick i.val 14) (.read y (start.mem y)) ∧
    Transfer P start (tick i.val 15) (.read z (start.mem z)) ∧
    Transfer P start (tick i.val 18) (.write (D.sums+i.val)
      (start.mem x + start.mem y + start.mem z)) ∧
    tick i.val 18 < pairTicks (u*v) n := by
  intro x y z
  obtain ⟨sumWidth, hu, hv⟩ := fit.allowances wide
  obtain ⟨_, path, _⟩ := pair_exact (lay.pair hu hv) input.pair fit.left fit.right fit.shift sumWidth
  have trace := path.accesses P start rfl live code.first
  have rx : start.mem x = X i.divNat.divNat i.modNat := input.left _ _
  have ry : start.mem y = Y i.divNat.modNat i.modNat := input.right _ _
  have rz : start.mem z = h i.modNat := input.shift _
  rw [rx, ry, rz]
  refine ⟨transfer_of_log trace ?_, transfer_of_log trace ?_,
    transfer_of_log trace ?_, transfer_of_log trace ?_, ?_⟩
  · rw [pair_slot _ _ _ _ _ _ (by decide)]
    rfl
  · rw [pair_slot _ _ _ _ _ _ (by decide)]
    rfl
  · rw [pair_slot _ _ _ _ _ _ (by decide)]
    rfl
  · rw [pair_slot _ _ _ _ _ _ (by decide)]
    rfl
  · unfold tick pairTicks writerTicks
    omega

#print axioms word_transfers

end CVPRelease.SparsePairs
