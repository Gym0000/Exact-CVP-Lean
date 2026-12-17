import ExactCVP.ReleaseScoreRAMSelect

/-!
# Explicit logarithmic cost and memory-only calling conventions

The chosen window adds a comparison bit to the score width. All address
and branch-target contributions are paid at the maximum of the memory and
program endpoints. Neither the old scores nor the old scratch contents
occur in this price.
-/

namespace CVPRelease.ScoreRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog loopLog_length)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open Edge (RegionFits tableView rowView)

def window (H w m n : ℕ) : Window := ⟨258, H, scoreWidth w m n + 1, by decide⟩

def wordBound (H L w m n : ℕ) :=
  4*w + 2*n.size + m.size + (max H L).size + 5

def tickPrice (H L w m n : ℕ) :=
  1 + 3*(max H L).size + (wordBound H L w m n + 1)^2

theorem window_fits (H w m n : ℕ) :
    scoreWidth w m n + 1 ≤ ((window H w m n).env 0).width := by
  simp only [window, Window.env]
  omega

theorem window_width (H L w m n : ℕ) :
    ((window H w m n).env L).width = wordBound H L w m n := by
  change scoreWidth w m n + 1 + (max H L).size + 2 = _
  unfold scoreWidth dotWidth wordBound
  omega

theorem window_price (H L w m n : ℕ) : (window H w m n).unit L = tickPrice H L w m n := by
  rw [Window.unit, window_width]
  rfl

theorem score_space : scoreWrites.card = 13 := by decide

theorem table_space {out u : ℕ} (high : 258 ≤ out) : (tableWrites out u).card = u + 15 := by
  have dis : Disjoint lowWrites (rg out u) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    rw [mem_lowWrites] at ha
    rw [mem_rg] at hb
    omega
  rw [tableWrites, Finset.card_union_of_disjoint dis, show lowWrites.card = 15 by decide]
  simp [rg, Nat.add_comm]

theorem select_space {out u : ℕ} (high : 258 ≤ out) : (selectWrites out u).card = u + 21 := by
  have eq : selectWrites out u = tableWrites out u ∪ rg 32 6 := by
    ext a
    rw [mem_selectWrites, Finset.mem_union, mem_tableWrites, mem_rg]
    omega
  have dis : Disjoint (tableWrites out u) (rg 32 6) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    rw [mem_tableWrites] at ha
    rw [mem_rg] at hb
    omega
  rw [eq, Finset.card_union_of_disjoint dis, table_space high, show (rg 32 6).card = 6 by decide]

/-- A deterministic return at a caller-selected placement, with both a
logical and a physical frame and a uniform bound on the real log charge. -/
structure Returned (H L w m n : ℕ) (P : Program) (s b : State) (len ticks bound : ℕ)
    (F : Finset ℕ) : Prop where
  run_eq : run P ticks s = PMF.pure b
  next : b.pc = s.pc+len
  live : b.halted = false
  budget : ticks ≤ bound
  words : LinkedBounds.PrefixBounds P s ticks H (wordBound H L w m n)
  time : b.time ≤ s.time + tickPrice H L w m n * bound
  writes : WritePrefix P s ticks F
  frame : ∀ k ≤ ticks, ∀ c ∈ (run P k s).support, SameOutside F s.mem c.mem

variable {H L w m n u p q r out : ℕ} {P : Program} {s : State}

theorem returned_of_path {t : Text} {a : Memory} {ticks bound : ℕ} {F : Finset ℕ}
    {post : Memory → Prop} (path : ExactRun (window H w m n) t s.mem a ticks F)
    (postcond : post a) (rate : ticks ≤ bound) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered t) s.pc)) (limit : s.pc + (lowered t).size ≤ L) :
    ∃ b, Returned H L w m n P s b (lowered t).size ticks bound F ∧ post b.mem := by
  obtain ⟨b, pc, running, result, span, time, writes, frame⟩ :=
    path.placed (post := post) postcond P s rfl live code L limit
  refine ⟨b, ⟨span.run, pc, running, rate, ?_, ?_, writes, frame⟩, result⟩
  · rw [← window_width]
    exact span.prefix
  · rw [← window_price]
    exact time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ rate) _)

/-- Start from the scalar ABI and word bounds on exactly the three arrays.
All quantities in the postcondition are read from the entry state. -/
theorem score_from_memory (lay : Layout (window H w m n) p q r m n)
    (args : Args p q r m n s.mem)
    (hx : RegionFits s.mem p (m*n) w) (hv : RegionFits s.mem q m w) (hz : RegionFits s.mem r n w)
    (live : s.halted = false) (code : At P s.pc (scoreProgram s.pc)) (limit : s.pc+33 ≤ L) :
    ∃ b, Returned H L w m n P s b 33 (scoreTicks m n) (17*((m+1)*(n+1))) scoreWrites ∧
      Scored p q r w (tableView s.mem p m n) (rowView s.mem q m) (rowView s.mem r n) b.mem := by
  have h : ScoreInput p q r (tableView s.mem p m n) (rowView s.mem q m) (rowView s.mem r n) s.mem :=
    ⟨args, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨_, path, post⟩ := score_exact lay h hx.rows (fun i => hv _ i.isLt) (fun i => hz _ i.isLt)
    (Nat.le_of_succ_le (window_fits ..))
  exact returned_of_path (post := Scored p q r w (tableView s.mem p m n)
    (rowView s.mem q m) (rowView s.mem r n)) path.toExactRun post (score_rate m n).2 live code limit

theorem table_from_memory (lay : TableLayout (window H w m n) p q r out m n u)
    (args : TableArgs p q r out m n u s.mem)
    (hx : RegionFits s.mem p (m*n) w) (hv : RegionFits s.mem q m w)
    (hz : RegionFits s.mem r (u*n) w)
    (live : s.halted = false) (code : At P s.pc (tableProgram s.pc)) (limit : s.pc+44 ≤ L) :
    ∃ b, Returned H L w m n P s b 44 (tableTicks u m n) (17*((u+1)*(m+1)*(n+1)))
      (tableWrites out u) ∧ Written p q r out w (tableView s.mem p m n) (rowView s.mem q m)
        (tableView s.mem r u n) b.mem := by
  have h : TableInput p q r out (tableView s.mem p m n) (rowView s.mem q m)
      (tableView s.mem r u n) s.mem := ⟨args, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨_, path, post⟩ := table_exact lay h hx.rows (fun i => hv _ i.isLt) hz.rows
    (Nat.le_of_succ_le (window_fits ..))
  exact returned_of_path (post := Written p q r out w (tableView s.mem p m n)
    (rowView s.mem q m) (tableView s.mem r u n)) path.toExactRun post (table_rate u m n).2 live code limit

theorem select_from_memory (hu : 0 < u) (lay : TableLayout (window H w m n) p q r out m n u)
    (args : TableArgs p q r out m n u s.mem)
    (hx : RegionFits s.mem p (m*n) w) (hv : RegionFits s.mem q m w)
    (hz : RegionFits s.mem r (u*n) w)
    (live : s.halted = false) (code : At P s.pc (selectProgram s.pc)) (limit : s.pc+63 ≤ L) :
    ∃ b, Returned H L w m n P s b 63 (selectTicks u m n) (28*((u+1)*(m+1)*(n+1)))
      (selectWrites out u) ∧ Selected p q r out w (tableView s.mem p m n) (rowView s.mem q m)
        (tableView s.mem r u n) b.mem := by
  have h : TableInput p q r out (tableView s.mem p m n) (rowView s.mem q m)
      (tableView s.mem r u n) s.mem := ⟨args, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨_, path, post⟩ := select_exact hu lay h hx.rows (fun i => hv _ i.isLt) hz.rows
    (window_fits ..)
  exact returned_of_path (post := Selected p q r out w (tableView s.mem p m n)
    (rowView s.mem q m) (tableView s.mem r u n)) path post (select_rate u m n) live code limit

#print axioms score_from_memory
#print axioms table_from_memory
#print axioms select_from_memory

end CVPRelease.ScoreRAM
