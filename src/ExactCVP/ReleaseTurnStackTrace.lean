import ExactCVP.ReleaseTurnStackTrials

/-! # Effective addresses observed at the actual fetched instructions -/

namespace CVPRelease.TurnStack

open LinftySVP.Algorithm (Program State Memory run run_add bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg Checked)

open Chunks (blockLog indirect Access)

variable {rs : List Reg} {F H w j i : ℕ} {P : Program} {s t z : State} {m a : Memory}
    {xs ys : List (Option Access)} {event : Option Access}

theorem seen_at (h : Chunks.Follows P s xs) (hit : xs[j]? = some event)
    (seen : z ∈ (run P j s).support) : indirect z.mem P[z.pc]? = event := by
  obtain ⟨len, eq⟩ := List.getElem?_eq_some_iff.mp hit
  exact (h j len z seen).trans eq

theorem seen_after (h : Chunks.Follows P s (xs ++ ys)) (hit : xs[j]? = some event)
    (seen : z ∈ (run P j s).support) : indirect z.mem P[z.pc]? = event := by
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  exact seen_at h ((List.getElem?_append_left lt).trans hit) seen

/-- All six link ticks, including both indirect stores. -/
theorem push_link (paid : Paid P (pushOps rs) (top F rs) w (pushWrites F rs) s t)
    (entry : Entry F s.mem) (lt : j < 6) (seen : z ∈ (run P j s).support) :
    indirect z.mem P[z.pc]? =
      ([none, some (.read 257 (s.mem 257)), some (.write F (s.mem 257)),
        some (.write 257 F), none, none] : List (Option Access))[j] := by
  have obs := paid.log
  rw [pushOps, Spill.log_append, Spill.log_append, List.append_assoc,
    link_log entry.high entry.cursor] at obs
  exact seen_after obs (List.getElem?_eq_getElem lt) seen

/-- The first load is from 257, even if register 212 is negative. The next load
uses the address obtained by that instruction and the store restores the signed link. -/
theorem pop_link (paid : Paid P (popOps rs) (top F rs) w (popWrites rs) s t)
    (saved : Saved F rs m s.mem) (lt : j < 6) (seen : z ∈ (run P j s).support) :
    indirect z.mem P[z.pc]? =
      ([none, some (.read 257 F), some (.read F (m 257)), some (.write 257 (m 257)),
        none, none] : List (Option Access))[j] := by
  have obs := paid.log
  rw [popOps, Spill.log_append, Spill.log_append, List.append_assoc,
    unlink_log saved.high saved.anchor, saved.parent] at obs
  exact seen_after obs (List.getElem?_eq_getElem lt) seen

theorem seen_slot {d : Spill.Direction} {u : Memory} {val : ℤ}
    (obs : Chunks.Follows P s (xs ++ (blockLog (Spill.ops d ptr 0 rs) u ++ ys)))
    (len : xs.length = 6) (ok : Valid rs) (hi : 265 ≤ F) (base : u 212 = ((F+1 : ℕ) : ℤ))
    (ix : i < rs.length) (word : u (Spill.src d rs[i] (F+1+i)) = val)
    (seen : z ∈ (run P (6+(3*i+2)) s).support) :
    indirect z.mem P[z.pc]? = some (Spill.access d (F+1+i) val) := by
  have log := Spill.log_at ok.1 (by omega : 258 ≤ F+1) base d 0 ix (by decide : 2 < 3)
  simp only [Nat.add_zero, ite_true, word] at log
  have lt := (List.getElem?_eq_some_iff.mp log).choose
  apply seen_at obs _ seen
  rw [List.getElem?_append_right (by omega), len, Nat.add_sub_cancel_left,
    List.getElem?_append_left lt, log]

theorem push_store (paid : Paid P (pushOps rs) (top F rs) w (pushWrites F rs) s t)
    (entry : Entry F s.mem) (ok : Valid rs) (ix : i < rs.length)
    (seen : z ∈ (run P (6+(3*i+2)) s).support) :
    indirect z.mem P[z.pc]? = some (.write (F+1+i) (s.mem rs[i].val)) := by
  have hi := entry.high
  obtain ⟨u, h, _, _, base⟩ := link_checked (W := win (F+1) (bits (s.mem 257))) hi
    (Nat.lt_succ_self _) entry.cursor le_rfl
  have obs := paid.log
  rw [pushOps, Spill.log_append, Spill.log_append, List.append_assoc,
    link_log hi entry.cursor, h.out] at obs
  have word : u rs[i].val = s.mem rs[i].val := by
    apply h.frame
    rw [Finset.mem_insert, not_or]
    exact ⟨by omega, ok.away (List.getElem_mem ix)⟩
  exact seen_slot obs rfl ok hi base ix word seen

theorem pop_load (paid : Paid P (popOps rs) (top F rs) w (popWrites rs) s t)
    (saved : Saved F rs m s.mem) (ok : Valid rs) (ix : i < rs.length)
    (seen : z ∈ (run P (6+(3*i+2)) s).support) :
    indirect z.mem P[z.pc]? = some (.read (F+1+i) (m rs[i].val)) := by
  have hi := saved.high
  obtain ⟨u, h, _, base⟩ := unlink_checked (W := win (F+1) (bits (s.mem F))) hi
    (Nat.lt_succ_self _) saved.anchor le_rfl
  have obs := paid.log
  rw [popOps, Spill.log_append, Spill.log_append, List.append_assoc,
    unlink_log hi saved.anchor, h.out] at obs
  have word : u (F+1+i) = m rs[i].val :=
    (h.frame _ (by rw [mem_control]; omega)).trans (saved.words i ix)
  exact seen_slot obs rfl ok hi base ix word seen

theorem backup_trace (paid : Paid P backup (H+1) w (backupWrites H) s t)
    (base : s.mem 129 = (H : ℤ)) :
    Chunks.Follows P s [none, some (.read 257 (s.mem 257)), some (.write H (s.mem 257)),
      none, none] := by
  rw [← backup_log base]
  exact paid.log

theorem recover_trace (paid : Paid P recover (H+1) w recoverWrites s t)
    (h : Backed H m a) (g : SwitchExit H a s.mem) :
    Chunks.Follows P s [none, none, some (.read H (m 257)), none, some (.write 257 (m 257))] := by
  have obs := paid.log
  rw [recover_log h.high (g.cursor.trans h.cursor), g.cell h] at obs
  exact obs

#print axioms pop_link
#print axioms push_store
#print axioms pop_load
#print axioms backup_trace
#print axioms recover_trace

end CVPRelease.TurnStack
