import ExactCVP.ReleaseGroupOrderCore

/-!
# Scattering the inclusive ends

For each sorted position k write k at stop + home[sorted[k]]. Intermediate
values at that home need no specification until k reaches the end of its
group. Thereafter every remaining write is at a different home.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.GroupOrder
open Slots (home)
open StableLast (Area lastIDs)

variable {w : Window} {u src dst tab stop out b k : ℕ} {f : Fin u → ℕ}
variable {m v z : Memory} {i : Fin u} {xs ys : List (Fin u)}

/-- Three address calculations, two loads and one store. -/
def scatterOps : Ops :=
  [.add r[24] r[201] r[20], .load r[24] r[24],
   .add r[25] r[207] r[24], .load r[25] r[25],
   .add r[26] r[208] r[25], .store r[26] r[20]]

def scatter : Text := Radix.sweep (block scatterOps)

theorem scatter_clean : coinFree (lowered scatter) = true := rfl

theorem plus_width {x y : ℕ} (fit : x+y ≤ w.hi) :
    bits ((x : ℤ) + (y : ℤ)) ≤ (w.env 0).width := by
  simpa using address_word (w := w) fit

theorem scatterOps_run (lay : Layout w src dst tab stop out u b)
    (data : Resident src dst tab stop out b f m) (hk : k < u) (idx : m 20 = (k : ℤ))
    (word : m (dst+k) = (i.val : ℤ)) :
    Runs w (block scatterOps) m 6 (insert (stop+home f i) Radix.auxRegs)
      (fun v => v (stop+home f i) = (k : ℤ)) := by
  have room := lay.scratch.room
  have dh := lay.base.buffers.work.high
  have de := lay.base.buffers.work.bound
  have th := lay.space.high
  have te := lay.space.bound
  have se := lay.scratch.bound
  have lt := Slots.home_lt f i
  have dp : ((dst : ℤ) + (k : ℤ)).toNat = dst+k := by omega
  have tp : ((tab : ℤ) + (i.val : ℤ)).toNat = tab+i.val := by omega
  have sp : ((stop : ℤ) + (home f i : ℤ)).toNat = stop+home f i := by omega
  have nd (a : ℕ) (ha : a ≤ 256) : dst+k ≠ a := by omega
  have nt (a : ℕ) (ha : a ≤ 256) : tab+i.val ≠ a := by omega
  have wd : addressBits dst ≤ (w.env 0).width := address_word (by omega)
  have wt : addressBits tab ≤ (w.env 0).width := address_word (by omega)
  have ws : addressBits stop ≤ (w.env 0).width := address_word (by omega)
  have wk : addressBits k ≤ (w.env 0).width := address_word (by omega)
  have wi : addressBits i.val ≤ (w.env 0).width := address_word (by omega)
  have wh : addressBits (home f i) ≤ (w.env 0).width := address_word (i := home f i) (by omega)
  have wdp := plus_width (w := w) (x := dst) (y := k) (by omega)
  have wtp := plus_width (w := w) (x := tab) (y := i.val) (by omega)
  have wsp := plus_width (w := w) (x := stop) (y := home f i) (by omega)
  have base := data.sorted.saved.args.dest
  apply Runs.block
  · simp [scatterOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, base, data.table, data.scratch, idx, dp, tp, sp, nd, nt, word,
      data.stored i, wd, wt, ws, wk, wi, wh, wdp, wtp, wsp]
    omega
  · simp [scatterOps, writesIn, Named.Op.lower, Op.writeAddress, Op.eval, Finsupp.update_apply,
      base, data.table, data.scratch, idx, dp, tp, sp, nd, nt, word, data.stored i, Radix.auxRegs]
  · simp [scatterOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, base, data.table,
      data.scratch, idx, dp, tp, sp, nd, nt, word, data.stored i]

/-- Only the occupied homes become inputs to the chronological pass. -/
def Ends (stop : ℕ) (f : Fin u → ℕ) (m : Memory) : Prop :=
  ∀ i, m (stop+home f i) = (finalOffset f i : ℤ)

theorem scatter_run (lay : Layout w src dst tab stop out u b)
    (data : Resident src dst tab stop out b f m) :
    Runs w scatter m (11*u+6) (Distinct.scanWrites stop u)
      (fun v => Resident src dst tab stop out b f v ∧ Ends stop f v) := by
  let I (k : ℕ) (v : Memory) := Resident src dst tab stop out b f v ∧
    ∀ i, finalOffset f i < k → v (stop+home f i) = (finalOffset f i : ℤ)
  have high := lay.scratch.high
  have init : I 0 m := ⟨data, by simp⟩
  have stable : ∀ k {s v}, SameOutside Radix.motion s v → I k s → I k v := by
    rintro k s v fr ⟨r,h⟩
    refine ⟨r.frame lay high lay.keyStop lay.idStop lay.tabStop
      (fr.mono Finset.subset_union_left), ?_⟩
    intro i hi
    exact (fr _ (by
      simp only [Radix.motion, Finset.mem_insert, Finset.mem_singleton, show ctl = 256 from rfl]
      omega)).trans (h i hi)
  have step : ∀ k, k < u → ∀ s, s 20 = (k : ℤ) → s 23 = 1 → I k s →
      Runs w (block scatterOps) s 6 (Radix.inner stop u) (I (k+1)) := by
    rintro k hk s idx _ ⟨r,h⟩
    have lt := hk.trans_eq r.ordered.length.symm
    let j := (Radix.passes f (List.finRange u) b)[k]'lt
    have word : s (dst+k) = (j.val : ℤ) := Radix.ids_iff.mpr r.sorted.output k lt
    have sub := Radix.slot_inner (dst := stop) (Slots.home_lt f j)
    refine (scatterOps_run lay r hk idx word).mono sub le_rfl ?_
    intro v fr last
    refine ⟨r.frame lay high lay.keyStop lay.idStop lay.tabStop
      (fr.mono (sub.trans Finset.subset_union_right)), ?_⟩
    intro i hi
    have iff : home f i = home f j ↔ home f i ≤ k ∧ k ≤ finalOffset f i :=
      end_slot r.ordered lt i
    by_cases e : finalOffset f i = k
    · have same := iff.mpr ⟨by unfold finalOffset at e; omega, e.ge⟩
      rw [same,e]
      exact last
    · have ne : home f i ≠ home f j := fun eq => by have := iff.mp eq; omega
      exact (fr _ (by simp only [Finset.mem_insert, Radix.auxRegs, mem_rg]; omega)).trans
        (h i (by omega))
  rw [show 11*u+6 = 3+(u*((6+2)+3)+3) by omega]
  apply (Radix.sweep_run I lay.scratch.room lay.scratch.count high data.sorted.saved.args.rows
    init stable step).result
  exact fun _ _ h => ⟨h.1,fun i => h.2 i (offset_lt f i)⟩

#print axioms scatterOps
#print axioms scatter
#print axioms scatter_run

end CVPRelease.GroupOrder
