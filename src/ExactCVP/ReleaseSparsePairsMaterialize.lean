import ExactCVP.ReleaseSparsePairsIndex

/-! # Reading signed words, adding the shift and producing the resident table -/

namespace CVPRelease.SparsePairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog)
open ScoreRAM (Traced)
open Chunks (blockLog indirect)

variable {W : Window} {s a b : LinftySVP.Algorithm.Memory} {D : Bases} {u v m n w : ℕ}
  {X : IntTable u n} {Y : IntTable v n} {h : Coeff n}

/-- Three real loads followed by two signed additions. Aliasing among the
read addresses is harmless. No old temporary enters the operand bounds. -/
theorem sum_exact {p q r : ℕ} {x y z : ℤ}
    (px : 258 ≤ p ∧ p < W.hi) (py : 258 ≤ q ∧ q < W.hi) (pz : 258 ≤ r ∧ r < W.hi)
    (ax : s 45 = (p : ℤ)) (ay : s 46 = (q : ℤ)) (az : s 47 = (r : ℤ))
    (rx : s p = x) (ry : s q = y) (rz : s r = z)
    (hx : LinftySVP.Algorithm.bits x ≤ w) (hy : LinftySVP.Algorithm.bits y ≤ w)
    (hz : LinftySVP.Algorithm.bits z ≤ w) (wide : w+2 ≤ (W.env 0).width) :
    ∃ a, Traced W (block sumOps) s a 5 temps (readLog p q r x y z) ∧ a 42 = x+y+z := by
  have wp : LinftySVP.Algorithm.addressBits p ≤ (W.env 0).width := address_word px.2.le
  have wq : LinftySVP.Algorithm.addressBits q ≤ (W.env 0).width := address_word py.2.le
  have wr : LinftySVP.Algorithm.addressBits r ≤ (W.env 0).width := address_word pz.2.le
  have q42 : q ≠ 42 := by omega
  have r42 : r ≠ 42 := by omega
  have r48 : r ≠ 48 := by omega
  have wxy := bits_add_bound _ _ hx hy
  have safe : safeBlock W sumOps s := by
    simp [sumOps, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval, operands, memoryAddresses, Finsupp.update_apply,
      ax, ay, az, q42, r42, r48, rx, ry, rz, wp, wq, wr]
    omega
  have writes : writesIn temps sumOps s := by
    simp [sumOps, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress, mem_temps]
  refine ⟨_, ⟨ExactRun.ofBlock sumOps safe writes, rfl, ?_⟩, ?_⟩
  · apply Observed.ops _ (by simp [sumOps, Named.Op.lower])
    simp [sumOps, readLog, blockLog, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval, indirect, Finsupp.update_apply, ax, ay, az,
      q42, r42, r48, rx, ry, rz]
  · simp [sumOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
      Finsupp.update_apply, ax, ay, az, q42, r42, r48, rx, ry, rz]

/-- All three reads in a round come from entry memory, including when
the two input tables share physical words. -/
theorem sum_produces (lay : PairLayout W D u v n) (input : PairInput D X Y h s)
    (hx : FitsTable w X) (hy : FitsTable w Y) (hh : Fits w h)
    (wide : w+2 ≤ (W.env 0).width) :
    Produces W sumWord 18 D.sums (flat (rows X Y h)) (sumLog D X Y h) s := by
  intro k a fr idx
  have cur := input.keep lay (fr.mono pair_sub)
  obtain ⟨b, first, row, col⟩ := column_exact lay.sums.room lay.sums.size k idx cur.args.stride
  have count := (first.frame 201 (by decide)).trans cur.args.rightCount
  obtain ⟨c, second, ix, iy⟩ := index_exact lay.sums.room lay.count k.divNat row count
  have sub : rg 45 2 ⊆ temps := by
    intro j hj
    rw [mem_rg] at hj
    rw [mem_temps]
    omega
  have decodePath := first.seq (second.enlarge sub)
  have inside : temps ⊆ pairWrites D (u*v) n :=
    (temps_sub.trans Finset.subset_union_left).trans pair_sub
  have decoded := cur.keep lay (decodePath.frame.mono inside)
  let i := k.divNat.divNat
  let j := k.divNat.modNat
  let l := k.modNat
  obtain ⟨d, addr, px, py, ph⟩ := addresses_exact lay decoded.args i j l ix iy
    ((second.frame 44 (by decide)).trans col)
  have ready := decoded.keep lay (addr.frame.mono inside)
  obtain ⟨e, loads, val⟩ := sum_exact ((lay.left.row i).atIndex l) ((lay.right.row j).atIndex l)
    (lay.shift.atIndex l) px py ph (ready.left i l) (ready.right j l) (ready.shift l)
    (hx i l) (hy j l) (hh l) wide
  exact ⟨e, decodePath.seq (addr.seq loads), val⟩

theorem start_exact (lay : PairLayout W D u v n) (args : PairArgs D u v n s) :
    ∃ a, Traced W (block startOps) s a 5 (pairWrites D (u*v) n) (List.replicate 5 none) ∧
      Cursor D.sums (u*v*n) 0 a ∧ a 215 = ((u*v : ℕ) : ℤ) := by
  have room := lay.sums.room
  have wuv : LinftySVP.Algorithm.bits ((u : ℤ)*v) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word lay.count
  have wn : LinftySVP.Algorithm.addressBits n ≤ (W.env 0).width := address_word lay.shift.size
  have wr : LinftySVP.Algorithm.addressBits D.sums ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans lay.sums.finish)
  have one : LinftySVP.Algorithm.bits 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have zero : LinftySVP.Algorithm.bits 0 ≤ (W.env 0).width := Nat.zero_le _
  have safe : safeBlock W startOps s := by
    simp [startOps, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval, operands, memoryAddresses, Finsupp.update_apply,
      args.leftCount, args.rightCount, args.stride, args.dest, lay.uBits, lay.vBits, wuv, wn, wr,
      one, zero]
    omega
  have writes : writesIn (pairWrites D (u*v) n) startOps s := by
    simp [startOps, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress,
      mem_pairWrites]
  refine ⟨_, ⟨ExactRun.ofBlock startOps safe writes, rfl,
    Observed.ops _ (by simp [startOps, Named.Op.lower]) rfl⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp [startOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
      Finsupp.update_apply, args.leftCount, args.rightCount, args.stride, args.dest]

/-- A standalone returning contract with the product count and one-past-end
pointer. The table can immediately be consumed as a ScoreRAM input. -/
structure Materialized (D : Bases) (X : IntTable u n) (Y : IntTable v n) (h : Coeff n)
    (s : LinftySVP.Algorithm.Memory) : Prop where
  input : PairInput D X Y h s
  count : s 215 = ((u*v : ℕ) : ℤ)
  cursor : Cursor D.sums 0 (u*v*n) s
  values : TableAt s D.sums (rows X Y h)
  control : s ctl = 1

theorem pair_exact (lay : PairLayout W D u v n) (input : PairInput D X Y h s)
    (hx : FitsTable w X) (hy : FitsTable w Y) (hh : Fits w h)
    (wide : w+2 ≤ (W.env 0).width) :
    ∃ a, Traced W pairText s a (pairTicks (u*v) n) (pairWrites D (u*v) n)
      (pairLog D X Y h) ∧ Materialized D X Y h a := by
  obtain ⟨a, init, cur, count⟩ := start_exact lay input.args
  have ready := input.keep lay init.frame
  have fit : Fits (W.env 0).width (flat (rows X Y h)) :=
    fun k => (rows_fit hx hy hh k.divNat k.modNat).trans wide
  obtain ⟨b, loop, done, vals, ctlDone⟩ := writer_exact lay.sums.high lay.sums.finish fit
    (sum_produces lay ready hx hy hh wide) (fun _ => rfl) cur
  have full := init.seq (loop.enlarge pair_sub)
  have free : 215 ∉ loopWrites D.sums (u*v*n) := by
    have := lay.sums.high
    rw [mem_loopWrites]
    omega
  exact ⟨b, full, input.keep lay full.frame, (loop.frame _ free).trans count,
    done, Edge.tableAt_iff_flat.mpr vals, ctlDone⟩

theorem pair_contract (lay : PairLayout W D u v n) (input : PairInput D X Y h s)
    (hx : FitsTable w X) (hy : FitsTable w Y) (hh : Fits w h)
    (wide : w+2 ≤ (W.env 0).width) :
    Runs W pairText s (pairTicks (u*v) n) (pairWrites D (u*v) n) (fun a =>
      Materialized D X Y h a ∧ SameOutside (pairWrites D (u*v) n) s a) ∧
    PrefixIn pairText s (pairTicks (u*v) n) (pairWrites D (u*v) n) ∧
    Observed pairText s (pairLog D X Y h) ∧
    ScoreRAM.stores (pairLog D X Y h) =
      List.ofFn (fun k => (D.sums+k.val, flat (rows X Y h) k)) := by
  obtain ⟨_, path, result⟩ := pair_exact lay input hx hy hh wide
  exact ⟨path.runs ⟨result, path.frame⟩, path.writes, path.accesses, pair_order ..⟩

#print axioms sum_produces
#print axioms pair_exact
#print axioms pair_contract

end CVPRelease.SparsePairs
