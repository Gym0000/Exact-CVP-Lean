import ExactCVP.ReleaseRootPassRound

/-! Chronological control flow with induction over unvisited IDs. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.RootPass

open Chronology
open Slots (Exact)
open Middle (Bases byHome slot)

variable {w : Window} {u B b k j n : ℕ} {p : Bases} {m v : Memory}
    {a : Layout u} {side : Fin u → Bool} {f : Fin u → ℕ}
    {i l x y : Fin u} {d e : Bool} {hs : List (Hit u)}

def tail (a : Layout u) (side : Fin u → Bool) (k b : ℕ) :=
  rootScan a side b (bank a side k) ((List.finRange u).drop k)

theorem tail_zero (a : Layout u) (side : Fin u → Bool) (k : ℕ) :
    tail a side k 0 = .zero := by rw [tail, rootScan]

theorem tail_end (a : Layout u) (side : Fin u → Bool) (b : ℕ) :
    tail a side u b = .zero := by
  rw [tail, List.drop_eq_nil_of_le List.length_finRange.le]
  cases b <;> rw [rootScan]

theorem tail_step (a : Layout u) (side : Fin u → Bool) (i : Fin u) (b : ℕ) :
    let h := hit a side i (b+1)
    tail a side i.val (b+1) =
      .step h.out h.reads (tail a side (i.val+1) (b+1-h.reads)) := by
  dsimp only [tail, hit]
  rw [Middle.suffix_cons i.isLt, rootScan, bank_step]

theorem tail_start (a : Layout u) (side : Fin u → Bool) (B : ℕ) :
    tail a side 0 B = rootPass a side B := by
  rw [tail, bank_zero, List.drop_zero, rootPass]

def loopCost (res : Report (Hit u)) := 32*res.events + 20*res.partners + 3

theorem loopCost_step (h : Chronology.Burst u) (res : Report (Hit u)) :
    loopCost (.step h.out h.reads res) =
      1+(29+20*h.reads)+2+loopCost res := by
  simp only [loopCost, Report.step]
  omega

theorem stop_exact (sp : Space w p u B) (st : Ready p a side B k b hs m)
    (done : k = u ∨ b = 0) :
    Exact w loop m 3 (writes p u hs.length)
      (fun z => Ready p a side B k b hs z ∧ z ctl = 1) := by
  have off : m 33 = 0 := by
    rw [st.gate, Burst.gate]
    split <;> omega
  exact Middle.stop_exact sp.room (regs_sub ctrl_mem) off ⟨st.ctrl sp, by simp⟩

/-- Both the execution and all transient writes share the same step index.
The frame includes only the output through the final actual cursor. -/
theorem loop_exact (sp : Space w p u B) (r : Ranks a f) (balance : k+j = u)
    (st : Ready p a side B k b hs m) :
    let res := tail a side k b
    Exact w loop m (loopCost res) (writes p u (hs ++ res.out).length)
      (fun z => Ready p a side B (k+res.events) (b-res.partners) (hs ++ res.out) z ∧
        z ctl = 1) := by
  dsimp only
  induction j generalizing k b m hs with
  | zero =>
    have eq : k = u := by omega
    subst k
    simp only [tail_end, loopCost, Report.zero, List.append_nil, Nat.sub_zero]
    exact stop_exact sp st (Or.inl rfl)
  | succ j ih =>
    cases b with
    | zero =>
      simp only [tail_zero, loopCost, Report.zero, List.append_nil, Nat.sub_zero]
      exact stop_exact sp st (Or.inr rfl)
    | succ b =>
      have hk : k < u := by omega
      let i : Fin u := ⟨k,hk⟩
      let h := hit a side i (b+1)
      let rest := tail a side (k+1) (b+1-h.reads)
      have gate : m 33 = ((b+1 : ℕ) : ℤ) := by
        rw [st.gate, Burst.gate, ite_eq_right hk.ne]
      have on : 0 < m (r[33] : Fin 256).val := by change 0 < m 33; omega
      have wide : bits (m (r[33] : Fin 256).val) ≤ (w.env 0).width := by
        change bits (m 33) ≤ _
        rw [gate]
        have := st.balance
        have := sp.quota
        exact address_word (by omega)
      have step : tail a side k (b+1) = .step h.out h.reads rest := tail_step a side i b
      have le : (hs ++ h.out).length ≤ ((hs ++ h.out) ++ rest.out).length := by
        rw [List.length_append (as := hs ++ h.out)]
        omega
      have path := (round_exact (i := i) sp r st.toCore).mono (writes_mono le) (fun _ _ h => h)
      rw [step, loopCost_step]
      simp only [Report.step, ← List.append_assoc, ← Nat.add_assoc k, ← Nat.sub_sub]
      refine Middle.more_exact sp.room (regs_sub ctrl_mem) on wide path ?_
      intro z hz
      exact ih (by omega : k+1+j = u) (hz.ctrl sp)

end CVPRelease.RootPass
