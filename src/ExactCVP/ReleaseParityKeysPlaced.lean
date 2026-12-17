import ExactCVP.ReleaseParityKeysSpace

/-! # One charged returning execution inside an arbitrary caller -/

namespace CVPRelease.ParityKeys

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open StableLast (Area)
open Edge (RowAt TableAt Fits FitsTable ExactRun Log loopLog loopLog_length Observed)
open ScoreRAM (Traced)
open WinnerRAM (Bases)
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, bits → bitCount,
  addressBits → addrBits, run → execute
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → opWrite

open LinftySVP.Algorithm renaming space → ramSpace
open Chunks (Follows)

variable {W : Window} {B : Bases} {n p out L k j : ℕ}
  {xs : List (Spec.Coeff n)} {score : Fin xs.length → ℤ}
  {P : Prog} {s a z : CPU}

theorem splice (before after : Prog) :
    AtPC (before ++ (program before.length ++ after)) before.length (program before.length) := by
  have h := (LinftySVP.Algorithm.Structured.At.self
    (before ++ (program before.length ++ after))).right.left
  simpa using h

theorem pack_placed (lay : PackLayout W p out xs.length n) (h : PackInput p out xs s.mem)
    (fit : FitsTable (W.env 0).width xs.get) (wide : n ≤ (W.env 0).width)
    (live : s.halted = false) (code : AtPC P s.pc (packProgram s.pc)) (limit : s.pc+27 ≤ L) :
    ∃ z, DistinctRows.Placed W L packText P s z (packTicks xs.length n)
      (packTicks xs.length n) (packWrites out xs.length) ∧
      Packed p out xs z.mem ∧ Follows P s (packLog p out xs) := by
  obtain ⟨v, tr, done⟩ := pack_exact lay h fit wide
  obtain ⟨z, rfl, pc, running, spans⟩ := tr.steps s rfl
  have span := spans P live code L limit
  have pre := tr.writes P s rfl live code
  exact ⟨z, ⟨le_rfl, span.run, pc, running live, span, span.time, span.time, tr.frame, tr.writes,
    pre, pre.frame⟩, done, tr.accesses P s rfl live code⟩

theorem join_transfers {w : ℕ} (path : execute P k s = PMF.pure a)
    (first : AtSteps P k s (Transfers w)) (second : AtSteps P j a (Transfers w)) :
    AtSteps P (k+j) s (Transfers w) := by
  intro i hi v hv
  by_cases early : i < k
  · exact first i early v hv
  · rw [show i = k+(i-k) by omega, LinftySVP.Algorithm.run_add, path, PMF.pure_bind] at hv
    exact second (i-k) (by omega) v hv

structure PrefixResult (W : Window) (p : ℕ) (B : Bases) (xs : List (Spec.Coeff n))
    (score : Fin xs.length → ℤ) (L : ℕ) (s v : CPU) : Prop where
  frame : SameOutside (writes B xs score) s.mem v.mem
  input : Input p B xs score v.mem
  saved : WinnerRAM.Preserved B (keys xs) (2^n) (Winners.ids (keys xs) score).length s.mem v.mem
  small : Small (W.env L).width s.mem v.mem
  space : ramSpace v.mem ≤ ramSpace s.mem + extraSpace W L xs.length

/-- The breakpoint is the actual return of the packer at PC+27. The winner
call starts there, with its full prefix, dictionary and charge certificates. -/
structure Placed (W : Window) (p : ℕ) (B : Bases) (xs : List (Spec.Coeff n))
    (score : Fin xs.length → ℤ) (L : ℕ) (P : Prog) (s z : CPU) (k : ℕ) : Prop where
  path : DistinctRows.Placed W L text P s z k (ticks xs.length n) (writes B xs score)
  result : Result s.mem p B xs score z.mem
  trace : Follows P s (packLog p B.keys xs)
  phases : ∃ a j, k = packTicks xs.length n + j ∧
    DistinctRows.Placed W L packText P s a (packTicks xs.length n)
      (packTicks xs.length n) (packWrites B.keys xs.length) ∧
    Packed p B.keys xs a.mem ∧ WinnerRAM.Placed W B (2^n) (keys xs) score L P a z j
  transfers : AtSteps P k s (Transfers (W.env L).width)
  every : ∀ j ≤ k, ∀ v ∈ (execute P j s).support, PrefixResult W p B xs score L s v
  peak : z.peak ≤ max s.peak (ramSpace s.mem + extraSpace W L xs.length)

/-- Link the two spans at the actual intermediate state. All prefix and
resource guarantees use the very same return time, including on ties. -/
theorem placed (lay : Layout W p B xs.length n) (h : Input p B xs score s.mem)
    (hx : FitsTable W.width xs.get) (hs : Fits W.width score)
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) (limit : s.pc+109 ≤ L) :
    ∃ z k, Placed W p B xs score L P s z k := by
  obtain ⟨v, tr, packed⟩ := pack_exact lay.pack h.pack (coeff_width hx) lay.wide
  obtain ⟨a, rfl, pc, running, spans⟩ := tr.steps s rfl
  rw [pack_size] at pc
  have start : AtPC P s.pc (packProgram s.pc) := code.first
  have next : AtPC P a.pc (WinnerRAM.program a.pc) := by rw [pc]; exact code.second
  have first := spans P live start L (by rw [pack_size]; omega)
  have pre := tr.writes P s rfl live start
  have initial : DistinctRows.Placed W L packText P s a (packTicks xs.length n)
      (packTicks xs.length n) (packWrites B.keys xs.length) :=
    ⟨le_rfl, first.run, pc, running live, first, first.time, first.time, tr.frame, tr.writes,
      pre, pre.frame⟩
  have trace := tr.accesses P s rfl live start
  have input := h.after_pack lay tr.frame packed
  obtain ⟨z, j, win⟩ := WinnerRAM.winnerRAM_placed lay.win input (win_fit hs) le_rfl
    (running live) next (L := L) (by omega)
  have span := first.join win.path.span
  have result := result_of_winner lay h hs tr.frame win.result
  have full : PrefixIn text s.mem (packTicks xs.length n+j) (writes B xs score) :=
    prefixIn_seq tr.steps tr.writes win.path.prefixIn
  have wp := full P s rfl live code
  have bound : packTicks xs.length n + j ≤ ticks xs.length n :=
    Nat.add_le_add_left win.path.bound _
  have ret : z.pc = s.pc + 109 := by rw [win.pc, pc]
  have io := join_transfers first.run
    (pack_transfers trace (fun i l => (coeff_width hx i l).trans (width_mono W L))
      (lay.wide.trans (width_mono W L))) (winner_transfers win.prices)
  have every : ∀ i ≤ packTicks xs.length n+j, ∀ y ∈ (execute P i s).support,
      PrefixResult W p B xs score L s y := by
    intro i hi y hy
    have fr := wp.frame i hi y hy
    have small := prefix_small span.prefix io hi hy
    exact ⟨fr, h.keep lay (fr.mono (writes_sub hs)), preserved lay hs fr, small,
      space_bound lay hs fr small⟩
  have hz : z ∈ (execute P (packTicks xs.length n+j) s).support := by rw [span.run]; simp
  exact ⟨z, _, ⟨bound, span.run, ret, win.path.live, span, span.time,
    span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _),
    result.frame, full, wp, wp.frame⟩, result, trace, ⟨a, j, rfl, initial, packed, win⟩, io,
    every, WinnerRAM.peak_bound (fun i hi y hy => (every i hi y hy).space) hz⟩

/-- Once the first loop returns, the complete key table remains intact on
every supported execution prefix of the second fragment. -/
theorem Placed.keys_live (r : Placed W p B xs score L P s z k)
    (lo : packTicks xs.length n ≤ j) (hi : j ≤ k) {v : CPU} (hv : v ∈ (execute P j s).support) :
    ∀ i : Fin xs.length, v.mem (B.keys+i.val) = key (xs.get i) := by
  obtain ⟨a, l, eq, pack, _, win⟩ := r.phases
  rw [← Nat.add_sub_of_le lo, LinftySVP.Algorithm.run_add, pack.path, PMF.pure_bind] at hv
  have keep := (win.every (j-packTicks xs.length n) (by omega) v hv).input
  exact fun i => (keep.keys i).trans (keys_cast xs i)

#print axioms join_transfers
#print axioms splice
#print axioms pack_placed
#print axioms placed
#print axioms Placed.keys_live

end CVPRelease.ParityKeys
