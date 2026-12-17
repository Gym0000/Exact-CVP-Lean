import ExactCVP.ReleaseHashBlockFrame

/-!
# One complete iteration

The offset pair is decoded once. The first two reads use the forward
offset and the third uses the reversed offset. All three stores use
the same padded offset in their respective output planes.
-/

namespace CVPRelease.HashBlock

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPRelease.Edge (ExactRun)

variable {N P B D r l target base dst : ℕ} {rhs : ℤ} {x : Block N}
  {W : Window} {m u : Memory}

/-- Three fields at the same logical position in the public query. -/
structure TripleAt (dst : ℕ) (q : Walk.Query P) (k : Fin (P*P)) (m : Memory) : Prop where
  first : m (dst+1+k.val) = q.1 k.divNat k.modNat
  second : m (dst+1+P*P+k.val) = q.2.1 k.divNat k.modNat
  third : m (dst+1+P*P+P*P+k.val) = q.2.2 k.divNat k.modNat

theorem ab_exact (lay : Layout W N P base dst)
    (ready : Ready x P base dst D r l target rhs m) (h : Widths x P D r l target rhs B)
    (hb : HashBounds W P D r l B) (hN : 0 < N) (k : Fin (P*P))
    (off : Offsets k.val (duplicate hN k.divNat) (duplicate hN k.modNat) m) :
    ∃ u, ExactRun W ab m u 10 {40,41,dst+1+k.val} ∧
      u (dst+1+k.val) = (input hN x P D r l target rhs).1 k.divNat k.modNat := by
  let i := duplicate hN k.divNat
  let j := duplicate hN k.modNat
  have lo := lay.dstLow
  have top := lay.srcEnd
  have last := lay.dstEnd
  unfold OutStream.zwtCount at last
  have ix := Edge.flat_bound i j
  dsimp only [i, j] at ix
  have data : m (base+(i.val*N+j.val)) = (x.ab i j : ℤ) := by
    rw [← Nat.add_assoc]
    exact ready.inputs.encoded.1 i j
  have wa : bits (x.ab i j : ℤ) ≤ B := Nat.size_le.mpr (h.entries i j).1
  have req := ready.inputs.request
  exact cell_exact r[212] r[35] r[26] r[243] r[244] (by decide) (by decide) (by decide)
    lay.srcLow (by omega) (by omega) (by omega) hb ready.regs req.source off.forward
    ready.outA off.index req.goal req.test data wa h.goal h.test

theorem bc_exact (lay : Layout W N P base dst)
    (ready : Ready x P base dst D r l target rhs m) (h : Widths x P D r l target rhs B)
    (hb : HashBounds W P D r l B) (hN : 0 < N) (k : Fin (P*P))
    (off : Offsets k.val (duplicate hN k.divNat) (duplicate hN k.modNat) m) :
    ∃ u, ExactRun W bc m u 10 {40,41,dst+1+P*P+k.val} ∧
      u (dst+1+P*P+k.val) = (input hN x P D r l target rhs).2.1 k.divNat k.modNat := by
  let i := duplicate hN k.divNat
  let j := duplicate hN k.modNat
  have hi := lay.srcLow
  have lo := lay.dstLow
  have top := lay.srcEnd
  have last := lay.dstEnd
  unfold OutStream.zwtCount at last
  have ix := Edge.flat_bound i j
  dsimp only [i, j] at ix
  have data : m (base+N*N+(i.val*N+j.val)) = (x.bc i j : ℤ) := by
    rw [← Nat.add_assoc]
    exact ready.inputs.encoded.2.1 i j
  have wa : bits (x.bc i j : ℤ) ≤ B := Nat.size_le.mpr (h.entries i j).2.1
  obtain ⟨u, runBC, stored⟩ := cell_exact r[24] r[35] r[27] r[21] r[21]
    (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    hb ready.regs ready.second off.forward ready.outB off.index ready.zero ready.zero data wa
    (Nat.zero_le _) (Nat.zero_le _)
  simp only [valueAt, sub_zero] at stored
  exact ⟨u, runBC, stored⟩

theorem ac_exact (lay : Layout W N P base dst)
    (ready : Ready x P base dst D r l target rhs m) (h : Widths x P D r l target rhs B)
    (hb : HashBounds W P D r l B) (hN : 0 < N) (k : Fin (P*P))
    (off : Offsets k.val (duplicate hN k.divNat) (duplicate hN k.modNat) m) :
    ∃ u, ExactRun W ac m u 10 {40,41,dst+1+P*P+P*P+k.val} ∧
      u (dst+1+P*P+P*P+k.val) = (input hN x P D r l target rhs).2.2 k.divNat k.modNat := by
  let i := duplicate hN k.divNat
  let j := duplicate hN k.modNat
  have hi := lay.srcLow
  have lo := lay.dstLow
  have top := lay.srcEnd
  have last := lay.dstEnd
  unfold OutStream.zwtCount at last
  have ix := Edge.flat_bound j i
  dsimp only [i, j] at ix
  have data : m (base+N*N+N*N+(j.val*N+i.val)) = (x.ca j i : ℤ) := by
    rw [← Nat.add_assoc]
    exact ready.inputs.encoded.2.2 j i
  have wa : bits (x.ca j i : ℤ) ≤ B := Nat.size_le.mpr (h.entries j i).2.2
  obtain ⟨u, runAC, stored⟩ := cell_exact r[25] r[36] r[28] r[21] r[21]
    (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    hb ready.regs ready.third off.reverse ready.outC off.index ready.zero ready.zero data wa
    (Nat.zero_le _) (Nat.zero_le _)
  simp only [valueAt, sub_zero] at stored
  exact ⟨u, runAC, stored⟩

/-- Exact local write set. Even at an intermediate tick this iteration
cannot touch the three words belonging to a different offset. -/
theorem body_exact (lay : Layout W N P base dst)
    (ready : Ready x P base dst D r l target rhs m) (h : Widths x P D r l target rhs B)
    (hb : HashBounds W P D r l B) (hN : 0 < N) (fit : N ≤ P) (k : Fin (P*P))
    (count : m 30 = ((k.val+1 : ℕ) : ℤ)) :
    ∃ u, ExactRun W body m u 43 (passWrites dst P k.val) ∧ u 30 = (k.val : ℤ) ∧
      TripleAt dst (input hN x P D r l target rhs) k u := by
  have lo := lay.dstLow
  have ixSub : rg 30 7 ⊆ passWrites dst P k.val := Finset.subset_union_left
  have aSub : ({40,41,dst+1+k.val} : Finset ℕ) ⊆ passWrites dst P k.val := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [mem_passWrites]
    omega
  have bSub : ({40,41,dst+1+P*P+k.val} : Finset ℕ) ⊆ passWrites dst P k.val := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [mem_passWrites]
    omega
  have cSub : ({40,41,dst+1+P*P+P*P+k.val} : Finset ℕ) ⊆ passWrites dst P k.val := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [mem_passWrites]
    omega
  have req := ready.inputs.request
  obtain ⟨s, decode, off⟩ := indices_exact lay hN fit k req.dim req.side ready.one ready.cut count
  have sub := pass_subset dst k
  have start := ready.keep lay (decode.frame.mono (ixSub.trans sub))
  obtain ⟨t, a, ha⟩ := ab_exact lay start h hb hN k off
  have mid := start.keep lay (a.frame.mono (aSub.trans sub))
  have off' := off.keep (by omega) a.frame
  obtain ⟨v, b, hb'⟩ := bc_exact lay mid h hb hN k off'
  have next := mid.keep lay (b.frame.mono (bSub.trans sub))
  have off'' := off'.keep (by omega) b.frame
  obtain ⟨u, c, hc⟩ := ac_exact lay next h hb hN k off''
  have keepA : v (dst+1+k.val) = t (dst+1+k.val) := by
    apply b.frame
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have keepAB (i : ℕ) (hi : dst < i) (lt : i < dst+1+P*P+P*P) : u i = v i := by
    apply c.frame
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact ⟨u, (decode.enlarge ixSub).seq ((a.enlarge aSub).seq
    ((b.enlarge bSub).seq (c.enlarge cSub))), (off''.keep (by omega) c.frame).index,
    (keepAB _ (by omega) (by omega)).trans (keepA.trans ha),
    (keepAB _ (by omega) (by omega)).trans hb', hc⟩

end CVPRelease.HashBlock

#print axioms CVPRelease.HashBlock.ab_exact
#print axioms CVPRelease.HashBlock.bc_exact
#print axioms CVPRelease.HashBlock.ac_exact
#print axioms CVPRelease.HashBlock.body_exact
