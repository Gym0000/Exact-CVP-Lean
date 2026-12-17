import ExactCVP.ReleaseWeightFrameReader

/-! # Placed execution with a single state, fuel, frame and price trace -/

namespace CVPRelease.WeightFrame

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open Spec (Basis Coeff)
open WindowTable (Layout Input variance rawBits base next joined joinedTicks joinedWindow Built)
open WeightJoin (rowBase scoreBase sums limit)

open WindowTable (combinedWindow)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
variable {W : Window} {v u : Memory} {a c f m l k n N w e Y B : ℕ}
    {X : Data m l} {y : Column m} {D : ℤ} {xs : List (Coeff (l-k))}
    {A : Basis m l} {t : Fin m → ℚ} {Q : ℚ}
variable {P : Program} {s z b : State} {j i : ℕ}

/-- The path retains the exact internal split. The charge is on the same
path in the given program, at the caller's initial clock and peak. -/
structure Execution (P : Program) (s z : State) (j f : ℕ) (X : Data m l) (y : Column m)
    (D : ℤ) (k : ℕ) (xs : List (Coeff (l-k))) (n : ℕ) : Prop where
  paid : PickRow.Charged (combinedWindow f X y D k xs n s.mem) P text s z j
    (ticks m l k xs.length n (rawBits s.mem)) (fee f X y D k xs n s)
    (writes f m l k xs.length)
  result : Result f X y D k xs (variance s.mem) n z.mem
  split : SplitRun (combinedWindow f X y D k xs n s.mem) s.mem z.mem j f X y D k xs n
    (rawBits s.mem)
  high : 257 < f

/-- The host can be chosen after the return state, even at a nonzero PC. -/
theorem placed (layout : Layout a c f m l k xs.length)
    (input : Input a c f X y D k xs n s.mem) (rep : GramRebase.Represents X y D A t)
    (full : LinearIndependent ℚ A.col) (hk : k ≤ l)
    (hq : 0 < xs.length → 0 < variance s.mem) (live : s.halted = false) :
    ∃ z j, Result f X y D k xs (variance s.mem) n z.mem ∧
      ∀ P, At P s.pc (program s.pc) → Execution P s z j f X y D k xs n := by
  obtain ⟨u,j,h⟩ := path layout input rep full hk hq (ScaledWeights.basis_small X y)
    le_rfl (WeightJoin.table_bound _ le_rfl) le_rfl
  obtain ⟨z,hz,ret⟩ := PickRow.returning live h.work.steps h.work.frame h.work.writes
  subst u
  have rate := fee_le f m n xs.length (ScaledWeights.basisBits X y) (bits D)
    (WeightJoin.tableBits xs.get) (rawBits s.mem) s.pc hk
  exact ⟨z,j,h.result,fun P here =>
    ⟨ret.charge clean h.count rate here,h.result,h.split,layout.high⟩⟩

namespace Execution

variable (x : Execution P s z j f X y D k xs n)
include x

theorem runs :
    Runs (combinedWindow f X y D k xs n s.mem) text s.mem
      (ticks m l k xs.length n (rawBits s.mem)) (writes f m l k xs.length)
      (fun u => u = z.mem ∧ Result f X y D k xs (variance s.mem) n u) :=
  x.paid.toReturn.runs x.paid.count ⟨rfl,x.result⟩

theorem frame : Frame f m l k xs.length s.mem z.mem := frame_of x.high x.paid.frame

theorem tail (old : Guest.Clean f s.mem) : Guest.Clean (z.mem 113).toNat z.mem :=
  x.result.ports.tail x.frame old

theorem during (hi : i ≤ j) (hb : b ∈ (run P i s).support) :
    Frame f m l k xs.length s.mem b.mem ∧
    (Guest.Clean f s.mem → Guest.Clean (frontier f m l k xs.length) b.mem) ∧
    b.halted = false ∧ b.time ≤ s.time + fee f X y D k xs n s ∧
    b.peak ≤ TapeRAM.baseline s + 2 * fee f X y D k xs n s ∧
    space b.mem ≤ TapeRAM.baseline s + 2 * fee f X y D k xs n s := by
  obtain ⟨on,fr,time,peak,sp⟩ := EndLeaf.prefix_safe x.paid i hi b hb
  have stable := frame_of x.high fr
  exact ⟨stable,stable.clean,on,time,peak,sp⟩

theorem words :
    let N := xs.length
    let H := WindowTable.joinedWidth m l n N.size (ScaledWeights.basisBits X y)
      (bits D) (WeightJoin.tableBits xs.get) (rawBits s.mem)
    PrefixBounds P s j (limit (next f m l k N) N + l)
      (H + addr f.size m l N.size s.pc.size + 2) := by
  intro N H
  exact x.paid.bounds.mono le_rfl (Nat.add_le_add_right
    (Nat.add_le_add_left (addr_le f m l k N s.pc) H) 2)

theorem capacity :
    let N := xs.length
    (z.mem 113).toNat = f + allocation m l k N ∧
    (z.mem 113).toNat ≤ f + (2*(l+1)*m + N*(l+5)) ∧
    (writes f m l k N).card = 77 + allocation m l k N ∧
    z.time ≤ s.time + (N+1) * feePoly f.size m l n (z.mem 113).toNat.size
      (ScaledWeights.basisBits X y) (bits D) (WeightJoin.tableBits xs.get)
      (rawBits s.mem) s.pc.size := by
  intro N
  rw [x.result.ports.free,Int.toNat_natCast]
  exact ⟨rfl,(WeightFrame.capacity f m l k N).2.1,writes_card x.high,
    x.paid.cost.trans (Nat.add_le_add_left (pointer_fee f m l k n N _ _ _ _ s.pc) _)⟩

/-- Zero is observable at the return PC, with no high store even in a prefix. -/
theorem empty (zero : xs.length = 0) :
    j = 10 ∧ run P 10 s = PMF.pure z ∧ z.mem 150 = 0 ∧ z.mem 151 = ↑f ∧
    z.mem 152 = ↑f ∧ z.mem 113 = ↑f ∧ PrefixIn text s.mem 10 emptyWrites ∧
    ∀ i ≤ 10, ∀ b ∈ (run P i s).support, SameOutside emptyWrites s.mem b.mem := by
  obtain ⟨eq,short⟩ := x.split.zero zero
  have p := x.result.ports
  rw [zero] at p
  refine ⟨eq,eq ▸ x.paid.returned,p.count,p.cumulative,p.table,?_,short.writes,?_⟩
  · simpa only [frontier,allocation,ite_true,Nat.add_zero] using p.free
  · exact (short.writes P s rfl x.paid.start x.paid.atPC).frame

end Execution

/-- Minimal empty entry, independently of any Gram representation. -/
theorem empty_placed (m : ℕ) (hf : 257 < f) (hk : k ≤ l)
    (rank : s.mem 216 = ↑l) (orig : s.mem 245 = ↑n) (cut : s.mem 217 = ↑k)
    (count : s.mem 233 = 0) (ptr : s.mem 211 = ↑f)
    (live : s.halted = false) (site : At P s.pc (program s.pc)) :
    let W := joinedWindow f m l k 0 n 0 0 0 0
    let price := feePoly f.size m l n 0 0 0 0 0 s.pc.size
    ∃ z, PickRow.Charged W P text s z 10 10 price emptyWrites ∧
      run P 10 s = PMF.pure z ∧ z.pc = s.pc+466 ∧ z.halted = false ∧
      Ports f m l k 0 n z.mem ∧ z.mem 150 = 0 ∧ z.mem 113 = ↑f ∧
      (∀ i ≤ 10, ∀ b ∈ (run P i s).support, ∀ d, 256 < d → b.mem d = s.mem d) ∧
      (Guest.Clean f s.mem → Guest.Clean (z.mem 113).toNat z.mem) ∧
      ∀ extra, run P (10+extra) s = run P extra z := by
  intro W price
  have hi : f ≤ W.hi := by
    unfold W joinedWindow limit sums WeightJoin.weights WeightJoin.pairs next scoreBase
      rowBase WeightJoin.targetBase base
    simp
    omega
  have hn : n.size ≤ W.width := by
    have bound : WindowTable.width m l n 0 0 0 0 0 ≤ W.width := Nat.le_add_right ..
    unfold WindowTable.width at bound
    exact (Setup.size_self n).trans (by omega)
  obtain ⟨u,h,out⟩ := empty_path m (by omega) (Nat.le_add_left ..) hk hn hi
    rank orig cut count ptr
  obtain ⟨z,hz,ret⟩ := PickRow.returning live h.steps h.frame h.writes
  subst u
  have rate : W.unit (s.pc+466) * 10 ≤ price := by
    have cap := fee_le f m n 0 0 0 0 0 s.pc hk
    rw [Nat.one_mul] at cap
    exact cap
  have paid := ret.charge clean le_rfl rate site
  have free : z.mem 113 = ↑f := by simpa [frontier,allocation] using out.free
  have high (i) (le : i ≤ 10) (b) (hit : b ∈ (run P i s).support) (d) (lo : 256 < d) :
      b.mem d = s.mem d := paid.during le hit d (by
    simp only [emptyWrites,saveWrites,portWrites,Finset.mem_union,Finset.mem_insert,
      Finset.mem_singleton]
    omega)
  refine ⟨z,paid,paid.returned,paid.pc,paid.live,out,out.count,free,high,?_,paid.resume⟩
  rw [free,Int.toNat_natCast]
  intro old d hd
  exact (high 10 le_rfl z (by rw [paid.returned]; simp) d (by omega)).trans (old d hd)

#print axioms placed
#print axioms Execution.runs
#print axioms Execution.during
#print axioms Execution.tail
#print axioms Execution.capacity
#print axioms Execution.empty
#print axioms empty_placed

end CVPRelease.WeightFrame
