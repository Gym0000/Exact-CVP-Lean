import ExactCVP.ReleaseCachePriceResident

/-! # Both shifted returns of the physical HotSetup image -/

namespace CVPRelease.CachePrice

open LinftySVP.Algorithm (Memory State Program bits)
open RSA.RAM.Lib (WordsAt)
open CVP.Parameters (Cost HasRate)
open LinkRate (length_rate scale_rate const_rate)
open Spec (Basis Coeff cvpBits)
open ActualTags (queries)
open WarmClear (gramBase scaleAt readX readV leftBase rightBase)
open WarmClear.Caches (leftCache rightCache)
open HotSetup (shift finish)
open GramRebase (cache)
open Greedy (Tapes replay)
open PickScan (Fraction)
open TapeRAM (Tape)
open InputBounds (W)

variable {m n L b r h F a j e : ℕ} {A B : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
  {w : Tape n} {u : Memory} {s : State} {P : Program} {p : Fraction} {q : ℚ}

/-- A single bound for both cache locations and the frontier following
the setup. The parameter r bounds the binary length of the old frontier. -/
def hotSize (L r h : ℕ) := allowance L (r + L + 2*L + 15) h

theorem hotSize_rate {R H : Cost} (hr : HasRate R 0) (hh : HasRate H 0) :
    HasRate (fun n L => hotSize L (R n L) (H n L)) 0 :=
  budget_rate (((hr.add length_rate).add (scale_rate 2 length_rate)).add (const_rate 15)) hh

theorem hotSize_le (L r h : ℕ) :
    publicSize L ≤ hotSize L r h ∧ W L ≤ hotSize L r h ∧ h ≤ hotSize L r h := by
  have le := allowance_le L (r + L + 2*L + 15) h
  exact ⟨le.1,(wire_le L).trans le.1,le.2.2⟩

theorem finish_bits (hm : m ≤ L) (hn : n ≤ L) (cap : F.size ≤ r) (h : ℕ) :
    (finish F m n).size ≤ hotSize L r h := by
  have sm := (Setup.size_self m).trans hm
  have sn := (Setup.size_self n).trans hn
  exact (HotSetup.cursor_size F m n).trans
    ((show F.size+m.size+2*n.size+15 ≤ r+L+2*L+15 by omega).trans (allowance_le _ _ _).2.1)

/-- One side read at its real pointers. In particular its denominator
is the actual high word at scaleAt j, also stored in its own cache. -/
structure Side (b F j a : ℕ) (A : Basis m n) (t : Fin m → ℚ) (u : Memory) : Prop where
  view : HotSetup.Side j A t u
  gram : HotSetup.Gram j a A t u
  resident : Resident b F (gramBase j m n) a (readX u j m n) (readV u j m n)
    (u (scaleAt j m n)) A t u
  read : HotSetup.cacheView u a n =
    cache (u (scaleAt j m n)) (readX u j m n) (readV u j m n)

theorem side (c : Canonical b A t) (front : F.size ≤ b)
    (low : 265 ≤ j) (before : WarmClear.afterSide j m n ≤ F)
    (high : 258 ≤ a) (room : a + CacheRAM.cells n ≤ F)
    (v : HotSetup.Side j A t u) (g : HotSetup.Gram j a A t u) : Side b F j a A t u := by
  have layout : LayerCache.Layout (gramBase j m n) F m n := by
    rw [WarmClear.afterSide,scaleAt] at before
    refine ⟨low.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..)),?_⟩
    rw [Nat.succ_mul, Nat.mul_comm n m]
    omega
  refine ⟨v,g,?_,?_⟩
  · rw [v.columns,v.rhs,v.list.scale]
    exact ⟨c.data,front,layout,v.list.gram,high,room,g.materialized⟩
  · rw [v.columns,v.rhs,v.list.scale]
    exact g.read

/-- Both materializations and the decoded tag belong to one and the same
exit. The integer matrices are related by cross multiplication. -/
structure Shifted (b F : ℕ) (A : Basis m n) (t : Fin m → ℚ) (w : Tape n) (u : Memory) : Prop where
  cursor : u 212 = (F : ℤ)
  shift : WordsAt u (u 218).toNat (List.ofFn (ActualTags.bitLift w))
  left : Side b F (u 219).toNat (u 233).toNat A (queries A t w).1 u
  right : Side b F (u 232).toNat (u 234).toNat A (queries A t w).2 u
  common : ∀ i j,
    readX u (u 219).toNat m n j i * u (scaleAt (u 232).toNat m n) =
    readX u (u 232).toNat m n j i * u (scaleAt (u 219).toNat m n)
  second : (u 233).toNat + CacheRAM.cells n = (u 234).toNat
  endp : (u 234).toNat + CacheRAM.cells n = F

theorem shifted (l : Canonical b A (queries A t w).1) (right : Canonical b A (queries A t w).2)
    (low : 265 ≤ F) (front : (finish F m n).size ≤ b)
    (o : HotSetup.Output true j F e A t w u) : Shifted b (finish F m n) A t w u := by
  obtain ⟨v₁,v₂⟩ := o.sides
  obtain ⟨g₁,g₂⟩ := o.caches rfl l.data.full
  have low₁ : 265 ≤ (u 219).toNat := by
    rw [o.ptr.left,Int.toNat_natCast,leftBase,shift]
    omega
  have join : WarmClear.afterSide (u 219).toNat m n = (u 232).toNat := by
    rw [o.ptr.left,o.ptr.right,Int.toNat_natCast,Int.toNat_natCast]; rfl
  have ends : WarmClear.afterSide (u 232).toNat m n ≤ (u 233).toNat := by
    rw [o.ptr.right,o.ptr.first,Int.toNat_natCast,Int.toNat_natCast]
    exact Nat.le_add_right ..
  have next : (u 233).toNat + CacheRAM.cells n = (u 234).toNat := by
    rw [o.ptr.first,o.ptr.second,Int.toNat_natCast,Int.toNat_natCast]; rfl
  have last : (u 234).toNat + CacheRAM.cells n = finish F m n := by
    rw [o.ptr.second,Int.toNat_natCast]; rfl
  have order (p : ℕ) : p ≤ WarmClear.afterSide p m n := by rw [WarmClear.after_eq]; omega
  have lo₂ := low₁.trans ((order _).trans_eq join)
  have lo₃ := lo₂.trans ((order _).trans ends)
  have across := (order (u 232).toNat).trans ends
  refine ⟨o.ports.free,o.shift_words,side l front low₁ ?_ ?_ ?_ v₁ g₁,
    side right front lo₂ ?_ ?_ last.le v₂ g₂,o.common,next,last⟩ <;> omega

/-- The original length suffices for both sides on every greedy tape and
every tag. There is no equality assumption between the two scale cells. -/
theorem hot_output (full : LinearIndependent ℚ B.col) (low : 265 ≤ F) (front : F.size ≤ r)
    (o : HotSetup.Output true j F e (replay B x n).basis t w u) (h : ℕ) :
    Shifted (hotSize (cvpBits B t).length r h) (finish F m n) (replay B x n).basis t w u := by
  have src := InputBounds.input full t
  obtain ⟨left,right⟩ := (replay_inputs full t x n).2 w
  have le := (hotSize_le (cvpBits B t).length r h).2.1
  exact shifted ⟨left.source.wire.trans le,left.source.data.widen le⟩
    ⟨right.source.wire.trans le,right.source.data.widen le⟩ low
    (finish_bits src.rows src.cols front h) o

/-- The same raw pair can be used on either side without changing it,
including when the two cleared instances have different denominators. -/
theorem Shifted.prices (o : Shifted b F A t w u) (raw : Raw b p) (q : ℚ) :
    Prices b F (u 233).toNat (readX u (u 219).toNat m n) (readV u (u 219).toNat m n)
      (u (scaleAt (u 219).toNat m n)) A p q ∧
    Prices b F (u 234).toNat (readX u (u 232).toNat m n) (readV u (u 232).toNat m n)
      (u (scaleAt (u 232).toNat m n)) A p q :=
  ⟨o.left.resident.quote raw q,o.right.resident.quote raw q⟩

/-- Actual fair setup at an arbitrary placement. All supported exits
carry both certificates. The caller may have an arbitrary movement
table in the old region, including a nonempty table of zero-length rows. -/
theorem hot (full : LinearIndependent ℚ B.col)
    (source : HotSetup.Source j F (replay B x n).basis t s.mem)
    (live : s.halted = false) (place : Guest.Placed P s.pc (HotSetup.code s.pc)) (h : ℕ) :
    let A := (replay B x n).basis
    let b := hotSize (cvpBits B t).length F.size h
    let len := (cvpBits A t).length
    ∃ μ, FlagImage.Stage P s (HotSetup.price true F m n len s.pc) (Draw.fairBits n)
        (HotSetup.Written true s j F len A t) μ ∧
      ∀ e ∈ μ.support,
        Shifted b (finish F m n) A t e.value e.state.mem ∧
        (∀ us : List (Coeff n), HotSetup.Rows j F m us s.mem →
          HotSetup.Rows j (finish F m n) m us e.state.mem) ∧
        (∀ i, 257 ≤ i → i < F → e.state.mem i = s.mem i) ∧
        rawAt e.state.mem 152 = rawAt s.mem 152 ∧ rawAt e.state.mem 154 = rawAt s.mem 154 := by
  intro A b len
  have rank := (Greedy.replay_represents B x full n).independent
  obtain ⟨μ,stage,_⟩ := HotSetup.dirty_stage (c := true) source (fun _ => rank) live (P := P) place
  refine ⟨μ,stage,?_⟩
  intro e he
  have out := (stage.post e he).1
  refine ⟨hot_output full source.low le_rfl out.result h,?_,out.old,?_,?_⟩
  · intro us rows
    have le : F ≤ finish F m n := by rw [HotSetup.finish_eq]; omega
    exact ⟨rows.high,rows.room.trans le,out.result.movement,
      (out.trial 105 (by decide) (by decide)).trans rows.count,
      FlagBank.table rows.data rows.high rows.room (fun _ lo hi => out.old _ (by omega) hi)⟩
  · exact congrArg₂ Fraction.mk (out.trial 152 (by decide) (by decide))
      (out.trial 153 (by decide) (by decide))
  · exact congrArg₂ Fraction.mk (out.trial 154 (by decide) (by decide))
      (out.trial 155 (by decide) (by decide))

#print axioms HotSetup.text
#print axioms HotSetup.code
#print axioms hotSize_rate
#print axioms shifted
#print axioms hot_output
#print axioms Shifted.prices
#print axioms hot

end CVPRelease.CachePrice
