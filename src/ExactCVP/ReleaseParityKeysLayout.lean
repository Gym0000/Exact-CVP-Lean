import ExactCVP.ReleaseParityKeysPack

/-!
# Joint layout and frame

The coefficients and scores are read-only and may alias each other. The key
array is a destination of packing and a source of selection. The address
ranges for the dictionaries are large, but the footprint uses only images
of the actual keys and the exact output prefix.
-/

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

variable {W : Window} {B : Bases} {n u p a : ℕ} {s v : Mem}
  {xs : List (Spec.Coeff n)} {score : Fin xs.length → ℤ}

structure Layout (W : Window) (p : ℕ) (B : Bases) (u n : ℕ) : Prop where
  win : WinnerRAM.Layout W B u (2^n)
  coeff : Area W p (u*n)
  coeffKeys : Disjoint (rg p (u*n)) (rg B.keys u)
  coeffWork : Disjoint (rg p (u*n)) (WinnerRAM.buffers B u (2^n))
  scoreKeys : Disjoint (rg B.scores u) (rg B.keys u)

theorem Layout.pack (lay : Layout W p B u n) : PackLayout W p B.keys u n :=
  ⟨lay.coeff, lay.win.keys, lay.coeffKeys⟩

/-- The dictionary address space already pays for every key bit. -/
theorem Layout.wide (lay : Layout W p B u n) : n ≤ (W.env 0).width := by
  have h : n < W.hi.size := Nat.lt_size.mpr lay.win.last.count
  change n ≤ W.width + (max W.hi 0).size + 2
  rw [Nat.max_zero]
  omega

/-- Entry memory specifies exactly nine descriptor words and the two
source tables. In particular it specifies no key or stamp values. -/
structure Input (p : ℕ) (B : Bases) (xs : List (Spec.Coeff n))
    (score : Fin xs.length → ℤ) (s : Mem) : Prop where
  args : WinnerRAM.Args s B xs.length
  dim : s 202 = (n : ℤ)
  base : s 217 = (p : ℤ)
  coeff : TableAt s p xs.get
  scores : RowAt s B.scores score

theorem Input.pack (h : Input p B xs score s) : PackInput p B.keys xs s :=
  ⟨h.dim, h.base, h.args.rows, h.args.keys, h.coeff⟩

def writes (B : Bases) (xs : List (Spec.Coeff n)) (score : Fin xs.length → ℤ) :=
  packWrites B.keys xs.length ∪
    WinnerRAM.writes B (keys xs) (Winners.ids (keys xs) score).length

def capacity (B : Bases) (u n : ℕ) :=
  packWrites B.keys u ∪ WinnerRAM.capacity B u (2^n)

theorem win_fit {w : ℕ} (hs : Fits w score) : WinnerRAM.Fits (2^n) w (keys xs) score :=
  ⟨keys_lt xs, hs⟩

theorem writes_sub {w : ℕ} (hs : Fits w score) :
    writes B xs score ⊆ capacity B xs.length n :=
  Finset.union_subset_union (Finset.Subset.refl _)
    (WinnerRAM.writes_sub (win_fit hs) (WinnerRAM.ids_le ..))

theorem Layout.low (lay : Layout W p B u n) (lo : 202 ≤ a) (hi : a ≤ 217) :
    a ∉ capacity B u n := by
  have := lay.win.keys.high
  have away : a ∉ WinnerRAM.buffers B u (2^n) := fun h => by have := lay.win.high h; omega
  simp only [capacity, Finset.mem_union, mem_packWrites, WinnerRAM.capacity, WinnerRAM.mem_regs,
    Finset.mem_insert, away, or_false]
  omega

theorem high_free (hi : 256 < a)
    (keyFree : a ∉ rg B.keys u) (workFree : a ∉ WinnerRAM.buffers B u (2^n)) :
    a ∉ capacity B u n := by
  simp only [capacity, packWrites, Finset.mem_union, Edge.mem_controlWrites,
    WinnerRAM.capacity, WinnerRAM.mem_regs, Finset.mem_insert, keyFree, workFree, or_false]
  omega

theorem Input.keep (h : Input p B xs score s) (lay : Layout W p B xs.length n)
    (fr : SameOutside (capacity B xs.length n) s v) : Input p B xs score v := by
  have keep (a : ℕ) (lo : 202 ≤ a) (hi : a ≤ 217) : v a = s a := fr a (lay.low lo hi)
  refine ⟨⟨(keep 210 (by decide) (by decide)).trans h.args.rows,
    (keep 211 (by decide) (by decide)).trans h.args.keys,
    (keep 212 (by decide) (by decide)).trans h.args.scores,
    (keep 213 (by decide) (by decide)).trans h.args.last,
    (keep 214 (by decide) (by decide)).trans h.args.winner,
    (keep 215 (by decide) (by decide)).trans h.args.best,
    (keep 216 (by decide) (by decide)).trans h.args.out⟩,
    (keep 202 (by decide) (by decide)).trans h.dim, (keep 217 (by decide) (by decide)).trans h.base,
    fun i j => ?_, fun i => ?_⟩
  · have mem := Edge.row_mem p i j
    have := lay.coeff.high
    exact (fr _ (high_free (by omega) (Finset.disjoint_left.mp lay.coeffKeys mem)
      (Finset.disjoint_left.mp lay.coeffWork mem))).trans (h.coeff i j)
  · have mem : B.scores+i.val ∈ rg B.scores xs.length :=
      mem_rg.mpr ⟨Nat.le_add_right .., by omega⟩
    have := lay.win.scores.high
    exact (fr _ (high_free (by omega) (Finset.disjoint_left.mp lay.scoreKeys mem)
      (Finset.disjoint_left.mp lay.win.scoresFree mem))).trans (h.scores i)

/-- The interface between the two pieces of physical code. -/
theorem Input.after_pack (h : Input p B xs score s) (lay : Layout W p B xs.length n)
    (fr : SameOutside (packWrites B.keys xs.length) s v) (done : Packed p B.keys xs v) :
    WinnerRAM.Input B (keys xs) score v := by
  have keep := h.keep lay (fr.mono Finset.subset_union_left)
  exact ⟨keep.args, done.offsets, keep.scores⟩

theorem writes_card (B : Bases) (xs : List (Spec.Coeff n)) (score : Fin xs.length → ℤ) :
    (writes B xs score).card ≤ 23 + 5*xs.length := by
  have pack : (packWrites B.keys xs.length).card ≤ 11 + xs.length := by
    apply (Finset.card_union_le ..).trans
    exact Nat.add_le_add (by decide) (by simp [rg])
  apply (Finset.card_union_le ..).trans
  have := WinnerRAM.writes_card B (keys xs) (Winners.ids (keys xs) score).length
  have := WinnerRAM.ids_le (keys xs) score
  omega

/-- The coefficient table starts at p, followed by keys, scores, three
dictionary address ranges and the output. Empty intervals may coincide. -/
def adjacent (p u n : ℕ) := WinnerRAM.adjacent (p+u*n) u (2^n)

def endpoint (p u n : ℕ) := p+u*n+3*u+3*2^n

theorem adjacent_layout (high : 256 < p) (bound : endpoint p u n ≤ W.hi) :
    Layout W p (adjacent p u n) u n := by
  unfold endpoint at bound
  refine ⟨WinnerRAM.adjacent_layout (by omega) bound, ⟨high, by omega⟩, ?_, ?_, ?_⟩
  · simp only [Finset.disjoint_left, mem_rg, adjacent, WinnerRAM.adjacent]
    intros
    omega
  · simp only [Finset.disjoint_left, mem_rg, WinnerRAM.mem_buffers, WinnerRAM.mem_tables,
      adjacent, WinnerRAM.adjacent]
    intros
    omega
  · simp only [Finset.disjoint_left, mem_rg, adjacent, WinnerRAM.adjacent]
    intros
    omega

#print axioms Layout.pack
#print axioms Input.pack
#print axioms win_fit
#print axioms writes_sub
#print axioms Layout.low
#print axioms high_free
#print axioms Layout.wide
#print axioms Input.keep
#print axioms Input.after_pack
#print axioms writes_card
#print axioms adjacent_layout

end CVPRelease.ParityKeys
