import ExactCVP.ReleaseRectKeepSegment

/-! # Caller-visible memory of one completed rectangle -/
namespace CVPRelease.RectKeep

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RectSetup (Bank Raw Space Ports Payload rowWidth coeffWidth)
open RecoverRows (Answer)
open CVPRelease.Flow
open CVP.Parameters (Schedule Fits)
open CVP.Parameters renaming block → exponent

variable {p : Bank} {n a b c d q : ℕ} {m u : Memory} {W : Window}
  {C : Twice.Cleared d n} {D : RecoverRows.Arrays n a b q}
  {R : Twice.Tables n a b c} {h : Spec.Coeff n} {H Z : Program} {s t : State}
variable {T : ℕ → ℕ} {plan : Schedule} {K : ℕ} {ρ δ : ℝ}
  {μ ν : PMF (Exit (Answer a b c n))} {x y : Exit (Answer a b c n)}
variable {z : State} {v : Answer a b c n}

/-- A final frame. The register bank lies outside this set even though
the search and reload may both write it. -/
def changes (p : Bank) (F : ℕ) := RectSetup.changes p F \ Spill.registers regs

/-- The next scoring pass can locate the candidate solely through 214
and allocate from 111. This also covers an empty candidate row. -/
structure Candidate (n w : ℕ) (row : Spec.Coeff n) (m : Memory) : Prop where
  address : 265 ≤ (m 214).toNat
  bounds : (m 214).toNat+n ≤ (m 111).toNat
  nonneg : 0 ≤ m 214 ∧ 0 ≤ m 111
  stored : Edge.RowAt m (m 214).toNat row
  width : ∀ i : Fin n, bits (m ((m 214).toNat+i.val)) ≤ w
  clean : Guest.Clean (m 111).toNat m

structure Result (Z : Program) (p : Bank) (C : Twice.Cleared d n)
    (D : RecoverRows.Arrays n a b q) (R : Twice.Tables n a b c) (h : Spec.Coeff n)
    (s : State) (v : Answer a b c n) (z : State) : Prop where
  pc : z.pc = s.pc + (program s.pc Z).length
  live : z.halted = false
  well : WellFormed z
  space : Space p n a b c d q
  bank : ∀ j, 134 ≤ j → j < 200 → z.mem j = s.mem j
  gap : z.mem 257 = s.mem 257
  old : ∀ j, 265 ≤ j → j < p.free → z.mem j = s.mem j
  data : Payload p C D R h z.mem
  saved : Saved p.free s.mem z.mem
  base : z.mem 126 = (p.free : ℤ)
  header : RecoverRows.Header (shifted p).decoder n z.mem
  answer : z.mem 214 = ((p.free+66 : ℕ) : ℤ)
  stored : ∀ i : Fin n, z.mem (p.free+66+i.val) = v.2 i ∧
    bits (z.mem (p.free+66+i.val)) ≤ coeffWidth D R h + 2
  frontier : ∃ F : ℕ, z.mem 111 = (F : ℤ) ∧ p.free+66+n ≤ F ∧
    F ≤ Arena.maximum ((shifted p).search n) a b c (2^exponent n) d (rowWidth C R h) ∧
    Guest.Clean F z.mem ∧ SameOutside (changes p F) s.mem z.mem
  selected : z.mem 211 = (v.1.1.val : ℤ) ∧ z.mem 212 = (v.1.2.1.val : ℤ) ∧
    z.mem 213 = (v.1.2.2.val : ℤ)
  value : v.2 = R.decode h v.1
  flag : (z.mem 210 = 0 ∧ v.1 = Incumbent.fallback (R.input C h)) ∨ z.mem 210 = 1

theorem final_frame {F : ℕ} (r : Raw p C D R h m) (lo : p.free+66+n ≤ F)
    (clean : Guest.Clean F u) (gap : u 257 = m 257)
    (bank : ∀ j, 134 ≤ j → j < 200 → u j = m j)
    (old : ∀ j, 265 ≤ j → j < p.free → u j = m j) : SameOutside (changes p F) m u := by
  have frame := RectSetup.final_frame (by omega : p.free ≤ F) r.clean clean gap old
  intro j hj
  by_cases inside : j ∈ Spill.registers regs
  · exact bank j (mem_regs.mp inside).1 (mem_regs.mp inside).2
  · exact frame _ (fun h => hj (Finset.mem_sdiff.mpr ⟨h, inside⟩))

theorem result (entry : Entry H p C D R h s t)
    (res : RectSetup.Result Z (shifted p) C D R h t x)
    (last : Restore H p.free c s.mem x.state z) : Result Z p C D R h s x.value z := by
  have hi := entry.input.space.high
  have old (i : ℕ) (lower : 265 ≤ i) (upper : i < p.free) : z.mem i = s.mem i :=
    (last.keep i (by omega)).trans ((res.old _ lower (by simp only [shifted]; omega)).trans
      (entry.path.frame _ (by rw [mem_enter]; omega)))
  obtain ⟨F, ptr, low, high, clean, fr⟩ := res.frontier
  change p.free+66+n ≤ F at low
  have gap : z.mem 257 = s.mem 257 := by
    have free : 257 ∉ RectSetup.changes (shifted p) F := by
      simp only [RectSetup.changes, shifted, Finset.mem_union, mem_rg]
      omega
    exact (last.keep _ (by decide)).trans
      ((fr 257 free).trans (entry.path.frame 257 (by rw [mem_enter]; omega)))
  have tail : Guest.Clean F z.mem :=
    fun i ge => (last.keep i (by omega)).trans (clean i ge)
  have same := final_frame entry.input low tail gap last.out.bank old
  have exportWords := last.out.reported
  refine ⟨?_, last.path.live, last.path.well res.well, entry.input.space, last.out.bank, gap, old,
    entry.input.data.keep entry.input.space old, ?_, last.out.base,
    res.header.keep (fun i _ _ => last.keep i (by omega)), last.out.answer, ?_,
    ⟨F, last.frontier.trans ptr, low, high, tail, same⟩,
    ⟨exportWords.x.trans res.selected.x, exportWords.y.trans res.selected.y,
      exportWords.z.trans res.selected.z⟩, res.value, ?_⟩
  · rw [last.path.pc, res.pc, entry.path.pc, program, List.length_append,
      List.length_append, enter_size, leave_size]
    omega
  · intro i lt
    exact (last.keep _ (by omega)).trans (entry.retained res i lt)
  · intro i
    rw [last.keep _ (by omega)]
    exact res.stored i
  · rw [exportWords.flag]
    exact res.flag.imp_right And.left

theorem Complete.result (e : Complete H Z T plan K p C D R h s ν)
    (y) (hy : y ∈ ν.support) : Result Z p C D R h s y.value y.state := by
  obtain ⟨t, μ, x, entry, body, hx, last, eq, _⟩ := e.route y hy
  rw [eq]
  exact RectKeep.result entry (body.result x hx) last

theorem Result.candidate (r : Result Z p C D R h s v z) :
    Candidate n (coeffWidth D R h + 2) v.2 z.mem := by
  obtain ⟨F, ptr, low, _, clean, _⟩ := r.frontier
  have hi := r.space.high
  constructor <;> simp only [r.answer, ptr, Int.toNat_natCast]
  · omega
  · exact low
  · exact ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩
  · exact fun i => (r.stored i).1
  · exact fun i => (r.stored i).2
  · exact clean

#print axioms final_frame
#print axioms result
#print axioms Complete.result
#print axioms Result.candidate

end CVPRelease.RectKeep

