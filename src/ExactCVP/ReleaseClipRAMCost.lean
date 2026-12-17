import ExactCVP.ReleaseClipRAMRun

/-! # Space, logarithmic price and arbitrary placement -/

namespace CVPRelease.ClipRAM

open LinftySVP.Algorithm (bits addressBits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun)

open Chunks (blockLog indirect)
open Edge (Observed Log loopLog)
open ScoreRAM (Traced)

variable {W : Window} {s y : Memory} {p q r m n u w : ℕ} {e : ℤ}
  {A : Spec.Basis m n} {X : IntTable m n} {z : Spec.Coeff n}
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.Structured (At fragment SameOutside)

variable {P : Program} {x b : State} {H L : ℕ}

theorem space (lay : Layout W p q r m n) : (writes q r m n).card = m+n+15 := by
  let small := insert 221 (insert 222 ScoreRAM.scoreWrites)
  have eq : writes q r m n = small ∪ (rg q m ∪ rg r n) := by
    ext a
    simp only [mem_writes, small, Finset.mem_union, Finset.mem_insert, ScoreRAM.mem_scoreWrites,
      mem_rg]
    omega
  have sep : Disjoint small (rg q m ∪ rg r n) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    simp only [small, Finset.mem_insert, ScoreRAM.mem_scoreWrites] at ha
    rw [Finset.mem_union, mem_rg, mem_rg] at hb
    have := lay.vHigh
    have := lay.zHigh
    omega
  rw [eq, Finset.card_union_of_disjoint sep, Finset.card_union_of_disjoint lay.qr,
    show small.card = 15 by decide]
  simp [rg, Nat.add_comm]

/-- The envelope includes the cost of the larger of data and code addresses. -/
def window (H w m n u : ℕ) : Window := ⟨258,H,width w m n u,by decide⟩
def wordBound (H L w m n u : ℕ) := width w m n u + (max H L).size + 2
def tickPrice (H L w m n u : ℕ) := 1 + 3*(max H L).size + (wordBound H L w m n u + 1)^2
def charge (H L w m n u : ℕ) := tickPrice H L w m n u * budget m n u

theorem window_wide (H w m n u : ℕ) :
    width w m n u ≤ ((window H w m n u).env 0).width := by
  simp only [window, Window.env]
  omega

theorem window_width (H L w m n u : ℕ) :
    ((window H w m n u).env L).width = wordBound H L w m n u := rfl

theorem window_price (H L w m n u : ℕ) :
    (window H w m n u).unit L = tickPrice H L w m n u := rfl

theorem width_bound (w m n u : ℕ) :
    width w m n u ≤ 4*w + 2*n.size + m.size + 2*u + 3 := by
  unfold width ScoreRAM.scoreWidth ScoreRAM.dotWidth
  omega

theorem charge_bound (H L w m n u : ℕ) :
    charge H L w m n u ≤ (1 + 3*(H.size+L.size) +
      (4*w + 2*n.size + m.size + 2*u + H.size + L.size + 6)^2) *
        (m*(10*n+23) + 5*u + 6*n + 32) := by
  have h : (max H L).size ≤ H.size + L.size := by
    rcases le_total H L with le | le
    · rw [max_eq_right le]; omega
    · rw [max_eq_left le]; omega
  have := width_bound w m n u
  unfold charge tickPrice budget wordBound
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add (by omega)
  apply Nat.pow_le_pow_left
  omega

/-- A single deterministic path with a live continuation. Every prefix has
the same frame and the span pays for each instruction in the placed code. -/
structure Returned (W : Window) (L : ℕ) (P : Program) (x b : State) (len k cap : ℕ)
    (E : Finset ℕ) (log : Log) : Prop where
  next : b.pc = x.pc+len
  live : b.halted = false
  span : Span W L P x b k
  steps : k ≤ cap
  time : b.time ≤ x.time + W.unit L * cap
  writes : WritePrefix P x k E
  frame : ∀ j ≤ k, ∀ c ∈ (run P j x).support, SameOutside E x.mem c.mem
  length : log.length = k
  accesses : Chunks.Follows P x log

theorem returned {t : Text} {a : Memory} {k cap : ℕ} {E : Finset ℕ}
    {log : Log} {post : Memory → Prop} (path : Traced W t x.mem a k E log)
    (result : post a) (bound : k ≤ cap) (live : x.halted = false)
    (here : At P x.pc (fragment ctl (lowered t) x.pc)) (limit : x.pc+(lowered t).size ≤ L) :
    ∃ b, Returned W L P x b (lowered t).size k cap E log ∧ post b.mem := by
  obtain ⟨b, pc, running, out, span, time, wr, fr⟩ :=
    path.placed (post := post) result P x rfl live here L limit
  exact ⟨b, ⟨pc, running, span, bound, time.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ bound) _), wr, fr, path.length, path.accesses P x rfl live here⟩, out⟩

theorem clip_placed (lay : Layout W p q r m n) (h : Input p q r u e X z x.mem)
    (scaled : Scaled A X e) (hx : FitsTable w X) (hz : Fits w z) (he : bits e ≤ w)
    (wide : width w m n u ≤ (W.env 0).width)
    (live : x.halted = false) (here : At P x.pc (clipProgram x.pc)) (limit : x.pc+73 ≤ L) :
    ∃ b, Returned W L P x b 73 (ticks m n u (Moves.inside A u z)) (budget m n u)
        (writes q r m n) (clipLog p q r u X z (Moves.inside A u z)) ∧
      Clipped p q r u w e A X z b.mem := by
  obtain ⟨_, path, result⟩ := clip_exact lay h scaled hx hz he wide
  exact returned (post := Clipped p q r u w e A X z) path result (ticks_le ..) live here limit

/-- Use entry memory for both signed arrays. Only those words and the
scale have payload width hypotheses. -/
theorem clip_from_memory (lay : Layout (window H w m n u) p q r m n)
    (args : Args p q r m n u e x.mem) (scaled : Scaled A (Edge.tableView x.mem p m n) e)
    (hx : Edge.RegionFits x.mem p (m*n) w) (hz : Edge.RegionFits x.mem r n w) (he : bits e ≤ w)
    (live : x.halted = false) (here : At P x.pc (clipProgram x.pc)) (limit : x.pc+73 ≤ L) :
    let raw := Edge.rowView x.mem r n
    let k := ticks m n u (Moves.inside A u raw)
    ∃ b, Returned (window H w m n u) L P x b 73 k (budget m n u) (writes q r m n)
        (clipLog p q r u (Edge.tableView x.mem p m n) raw (Moves.inside A u raw)) ∧
      Clipped p q r u w e A (Edge.tableView x.mem p m n) raw b.mem ∧
      run P k x = PMF.pure b ∧ LinftySVP.Algorithm.LinkedBounds.PrefixBounds P x k H (wordBound H L w m n u) ∧
      b.time ≤ x.time + charge H L w m n u := by
  have h : Input p q r u e (Edge.tableView x.mem p m n) (Edge.rowView x.mem r n) x.mem :=
    ⟨args, fun _ _ => rfl, fun _ => rfl⟩
  obtain ⟨b, ret, result⟩ := clip_placed lay h scaled hx.rows (fun i => hz _ i.isLt)
    he (window_wide ..) live here limit
  exact ⟨b, ret, result, ret.span.run, ret.span.prefix, ret.time⟩

#print axioms space
#print axioms window_width
#print axioms width_bound
#print axioms window_wide
#print axioms window_price
#print axioms returned
#print axioms charge_bound
#print axioms clip_placed
#print axioms clip_from_memory

end CVPRelease.ClipRAM
