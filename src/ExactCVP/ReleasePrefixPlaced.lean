import ExactCVP.ReleasePrefixGaps
import ExactCVP.ReleasePrefixTickets

/-!
Specialize the compositional proofs to a real caller program at any program counter.
The same step witness controls the deterministic return, instruction bounds, actual
write prefix and charged time. The caller can also use the `Runs` theorems directly.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

namespace CVPRelease.Prefix

/-- Return in the enclosing program. The machine's price uses the caller's code
limit `L` as well as the window, to cover absolute jump targets. -/
structure Returned (w : Window) (P : Program) (s : State) (L : ℕ) (t : Text)
    (budget : ℕ) (E : Finset ℕ) (post : Memory → Prop) (k : ℕ) (z : State) : Prop where
  steps : k ≤ budget
  pc : z.pc = s.pc + (lowered t).size
  live : z.halted = false
  result : post z.mem
  frame : SameOutside E s.mem z.mem
  traceWrites : WritePrefix P s k E
  span : Span w L P s z k
  time : z.time ≤ s.time + w.unit L * budget

variable {w : Window} {P : Program} {s z : State} {L k budget p q n : ℕ} {t : Text}
  {E : Finset ℕ} {post : Memory → Prop}

/-- The write guarantee holds on intermediate supported states as well as at return. -/
theorem Returned.during (r : Returned w P s L t budget E post k z) {j : ℕ} (hj : j ≤ k)
    {v : State} (hv : v ∈ (run P j s).support) : SameOutside E s.mem v.mem :=
  r.traceWrites.frame _ hj v hv

/-- Every source cell and all 56 pointer-bank registers are read-only throughout a pass. -/
theorem Returned.readOnly (r : Returned w P s L t budget (writes q n) post k z)
    (h : Layout w p q n) {j : ℕ} (hj : j ≤ k) {v : State} (hv : v ∈ (run P j s).support) :
    (∀ a, 200 ≤ a → a < 256 → v.mem a = s.mem a) ∧
    (∀ i < n, v.mem (p+i) = s.mem (p+i)) :=
  ⟨h.readOnly (r.during hj hv), fun _ hi => h.source le_rfl (r.during hj hv) hi⟩

theorem placed_run (cert : Runs w t s.mem budget E post) (live : s.halted = false)
    (atPC : At P s.pc (fragment ctl (lowered t) s.pc)) (limit : s.pc+(lowered t).size ≤ L) :
    ∃ k z, Returned w P s L t budget E post k z := by
  obtain ⟨u, k, path, small, out, frame, writes⟩ := cert
  obtain ⟨z, mem, pc, running, trace⟩ := path s rfl
  have span := trace P live atPC L limit
  exact ⟨k, z, small, pc, running live, mem.symm ▸ out, mem.symm ▸ frame,
    writes P s rfl live atPC, span, span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ small) _)⟩

theorem prefix_placed {ws : List ℕ} {b : ℕ} (h : Layout w p q ws.length)
    (d : Descriptor s.mem p q ws.length) (src : WordsAt s.mem p (encode ws))
    (bounded : ∀ a ∈ ws, a < 2^b) (width : b ≤ w.width) (live : s.halted = false)
    (atPC : At P s.pc (fragment ctl (lowered prefixText) s.pc))
    (limit : s.pc+(lowered prefixText).size ≤ L) :
    ∃ k z, Returned w P s L prefixText (prefixCost ws.length) (writes q ws.length)
      (PrefixResult s.mem p q ws) k z :=
  placed_run (prefix_run h d src bounded width) live atPC limit

theorem gap_placed {xs : List ℤ} (ne : xs ≠ []) (h : Layout w p q xs.length)
    (d : Descriptor s.mem p q xs.length) (src : WordsAt s.mem p xs)
    (width : costBits xs ≤ w.width) (live : s.halted = false)
    (atPC : At P s.pc (fragment ctl (lowered gapText) s.pc))
    (limit : s.pc+(lowered gapText).size ≤ L) :
    ∃ k z, Returned w P s L gapText (gapCost xs.length) (writes q xs.length)
      (GapResult p q xs ne) k z :=
  placed_run (gap_run ne h d src width) live atPC limit

/-- A continuation may implement a whole batch of queries. It receives the table
and total once. Its own certified budget is added to one preprocessing charge. -/
theorem prefix_then {ws : List ℕ} {b : ℕ} {m : Memory} (h : Layout w p q ws.length)
    (d : Descriptor m p q ws.length) (src : WordsAt m p (encode ws))
    (bounded : ∀ a ∈ ws, a < 2^b) (width : b ≤ w.width)
    (batch : ∀ u, SameOutside (writes q ws.length) m u → PrefixResult m p q ws u →
      Runs w t u budget E post) :
    Runs w (.seq prefixText t) m (prefixCost ws.length + budget) (writes q ws.length ∪ E) post :=
  (prefix_run h d src bounded width).seq batch

end CVPRelease.Prefix
