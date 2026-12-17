import ExactCVP.ReleaseTicketWalk

/-! Termination and exact execution of the returning loop and setup. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Ticket

variable {N base t lo hi d : ℕ} {w : Window} {m : Memory} {p : Fin N → ℕ}

theorem Entry.back (e : Entry m base p t) (b : Bounds w base p t) :
    Entry (m.update ctl 1) base p t := by
  apply e.frame b
  intro a ha
  have ne : a ≠ ctl := fun h => ha (h ▸ ctrl_mem)
  simp [Finsupp.update_apply, ne]

private theorem loop_closed (b : Bounds w base p t) (c : Cursor m lo hi)
    (br : Bracket p t lo hi) (closed : hi ≤ lo) (d : ℕ) :
    ∃ u, Path w writes loop m u (loopTicks p t (walk p t d lo hi))
        (loadLog base p (walk p t d lo hi)) ∧ Cursor u (index p t) (index p t) := by
  have low := br.lower
  have high := br.upper
  have eq : hi = lo := by omega
  subst hi
  rw [walk_closed]
  have zero : m 22 = 0 := by simp [c.gap]
  have off : ¬ 0 < m 22 := by rw [zero]; omega
  have word : bits (m 22) ≤ (w.env 0).width := by rw [zero]; exact Nat.zero_le _
  refine ⟨_, Path.finish (r := r[22]) (a := body) off b.room ctrl_mem word, ?_⟩
  rw [show index p t = lo by omega]
  exact c.back

/-- A loop entered with an interval shorter than `2^d` consumes at most `d`
probes. Its two endpoints coincide at the least strict upper bound on return. -/
theorem loop_path (b : Bounds w base p t) (sorted : Monotone p)
    (e : Entry m base p t) (c : Cursor m lo hi) (br : Bracket p t lo hi)
    (small : hi-lo < 2^d) :
    ∃ u, Path w writes loop m u (loopTicks p t (walk p t d lo hi))
        (loadLog base p (walk p t d lo hi)) ∧ Cursor u (index p t) (index p t) := by
  induction d generalizing lo hi m with
  | zero =>
    rw [pow_zero] at small
    exact loop_closed b c br (by omega) 0
  | succ d ih =>
    by_cases active : lo < hi
    · let i : Fin N := ⟨mid lo hi, (mid_bounds active).2.trans_le br.endOK⟩
      have hm : mid lo hi = i.val := rfl
      rw [walk_step p t d active br.endOK hm, loopTicks]
      have on : 0 < m 22 := by rw [c.gap]; omega
      have word : bits (m 22) ≤ (w.env 0).width := by
        rw [c.gap]
        exact address_word ((Nat.sub_le hi lo).trans (br.endOK.trans
          ((Nat.le_add_left N base).trans b.fits)))
      obtain ⟨v, first, cur⟩ := body_path b e c active br.endOK hm
      have next := (e.frame b first.frame).back b
      obtain ⟨u, tail, done⟩ := ih next cur.back (br.next sorted i) (gap_lt_pow p t hm small)
      exact ⟨u, Path.more (r := r[22]) on b.room ctrl_mem word first tail, done⟩
    · exact loop_closed b c br (le_of_not_gt active) (d+1)

/-- Exact path with no conditions on the initial contents of scratch registers. -/
theorem search_path (b : Bounds w base p t) (sorted : Monotone p) (e : Entry m base p t) :
    ∃ u, Path w writes search m u (ticks p t) (loadLog base p (visits p t)) ∧
      Cursor u (index p t) (index p t) := by
  obtain ⟨_, init, c⟩ := setup_path b e
  obtain ⟨u, rest, done⟩ := loop_path b sorted (e.frame b init.frame) c
    (Bracket.initial p t) (d := fuel N) (by simpa using lt_pow_fuel N)
  exact ⟨u, init.seq rest, done⟩

end CVPRelease.Ticket
