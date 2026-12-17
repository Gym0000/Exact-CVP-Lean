import ExactCVP.ReleaseMiddleDictionary

/-! Direct composition with the dictionary scan. The original keys and
ordered IDs remain resident for the caller, together with the dictionary
and side bits. There are no argument moves between the fixed texts. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Middle

open Chronology
open Slots (Exact)

variable {w : Window} {u src dst bitsN : ℕ} {p : Bases} {m v : Memory}
    {f : Fin u → ℕ} {side : Fin u → Bool} {xs ys : List (Fin u)}

/-- Extra regions used by a caller that also builds the dictionary. -/
structure CallerSpace (w : Window) (p : Bases) (src dst u : ℕ) : Prop
    extends Space w p u where
  keyHigh : 257 < src
  idHigh : 257 < dst
  keyEnd : src+u ≤ w.hi
  idEnd : dst+u ≤ w.hi
  keyId : apart src u dst u
  keyHome : apart src u p.home u
  idHome : apart dst u p.home u
  keyFlags : apart src u p.flags u
  idFlags : apart dst u p.flags u
  keyTmp : apart src u p.tmp (2*u)
  idTmp : apart dst u p.tmp (2*u)
  keyOut : apart src u p.out (3*u)
  idOut : apart dst u p.out (3*u)

theorem CallerSpace.slots (sp : CallerSpace w p src dst u) : Slots.Space w src dst p.home u :=
  ⟨Nat.lt_trans (by decide) sp.homeHigh, sp.homeEnd, sp.keyHome, sp.idHome⟩

theorem CallerSpace.layout (sp : CallerSpace w p src dst u)
    (width : ∀ i, (f i).size ≤ (w.env 0).width) : Slots.Layout w src dst p.home f :=
  ⟨sp.slots, Nat.lt_trans (by decide) sp.keyHigh, Nat.lt_trans (by decide) sp.idHigh,
    sp.keyEnd, sp.idEnd, width⟩

theorem CallerSpace.radix (sp : CallerSpace w p src dst u) (width : bitsN < (w.env 0).width) :
    Radix.Layout w src dst u bitsN bitsN :=
  ⟨Nat.lt_trans (by decide) sp.keyHigh, Nat.lt_trans (by decide) sp.idHigh, sp.keyId,
    sp.keyEnd, sp.idEnd, width.le, width⟩

theorem Extra.build (data : Extra p side m) (sp : Space w p u)
    (fr : SameOutside (Slots.footprint p.home u) m v) : Extra p side v := by
  have low := sp.homeHigh
  have high := sp.flagsHigh
  have sep := sp.sources
  unfold apart at sep
  have keep := fr.mono Slots.footprint_sub
  have reg (q : ℕ) (lo : 208 ≤ q) (hi : q ≤ 221) : v q = m q :=
    keep _ (by rw [Slots.mem_writes, Slots.mem_regs]; omega)
  exact ⟨(reg _ (by decide) (by decide)).trans data.flags,
    (reg _ (by decide) (by decide)).trans data.out,
    (reg _ (by decide) (by decide)).trans data.tmp,
    fun i => (keep _ (by rw [Slots.mem_writes, Slots.mem_regs]; omega)).trans (data.bits i)⟩

theorem Extra.sort (data : Extra p side m) (sp : CallerSpace w p src dst u)
    (fr : SameOutside (Radix.sortWrites dst u) m v) : Extra p side v := by
  have low := sp.idHigh
  have high := sp.flagsHigh
  have sep := sp.idFlags
  unfold apart at sep
  have reg (q : ℕ) (lo : 208 ≤ q) (hi : q ≤ 221) : v q = m q :=
    fr _ (by simp only [Radix.sortWrites, Finset.mem_insert, Radix.mem_writes]; omega)
  exact ⟨(reg _ (by decide) (by decide)).trans data.flags,
    (reg _ (by decide) (by decide)).trans data.out,
    (reg _ (by decide) (by decide)).trans data.tmp,
    fun i => (fr _ (by simp only [Radix.sortWrites, Finset.mem_insert, Radix.mem_writes]
                       omega)).trans (data.bits i)⟩

structure Built (p : Bases) (src dst : ℕ) (f : Fin u → ℕ) (ys : List (Fin u))
    (side : Fin u → Bool) (m : Memory) : Prop where
  dictionary : Slots.Result src dst p.home f ys m
  answers : KeyedResult p (byHome f) side f m

theorem keep_dictionary (sp : CallerSpace w p src dst u)
    (r : Slots.Result src dst p.home f ys m)
    (fr : SameOutside (footprint p (byHome f) side) m v)
    (answers : KeyedResult p (byHome f) side f v) : Built p src dst f ys side v := by
  have same := fr.mono footprint_sub
  have low := sp.tmpHigh
  have high := sp.outHigh
  have reg (q : ℕ) (lo : 200 ≤ q) (hi : q ≤ 201) : v q = m q :=
    same _ (by rw [mem_writes, mem_regs]; omega)
  have input := answers.physical.saved
  have keys : Pilot.B.KeysAt v src f := by
    have kh := sp.keyHigh
    have kt := sp.keyTmp
    have ko := sp.keyOut
    unfold apart at kt ko
    intro i
    exact (same _ (by rw [mem_writes, mem_regs]; omega)).trans (r.saved.keys i)
  have ids : WordsAt v dst (Radix.encode ys) := by
    have dh := sp.idHigh
    have dt := sp.idTmp
    have do' := sp.idOut
    unfold apart at dt do'
    apply wordsAt_frame r.saved.ids same
    apply Finset.disjoint_left.mpr
    simp only [mem_writes, mem_regs, mem_rg, Radix.encode, List.length_map, r.ordered.length]
    omega
  have saved : Groups.Input v src dst p.home f ys :=
    ⟨(reg _ (by decide) (by decide)).trans r.saved.source,
      (reg _ (by decide) (by decide)).trans r.saved.dest, input.rows, input.home, keys, ids⟩
  exact ⟨⟨saved,answers.physical.pos,answers.physical.ctrl,r.ordered,input.dictionary⟩,answers⟩

theorem continue_exact (sp : CallerSpace w p src dst u) (extra : Extra p side m)
    (r : Slots.Result src dst p.home f ys m) :
    Exact w middle m (ticks (byHome f) side) (footprint p (byHome f) side)
      (Built p src dst f ys side) :=
  (after_slots_exact sp.toSpace extra r).mono (Finset.Subset.refl _)
    (fun _ fr answers => keep_dictionary sp r fr answers)

def buildAndMiddle : Text := .seq Slots.scan middle

theorem buildAndMiddle_clean : coinFree (lowered buildAndMiddle) = true :=
  coinFree_seq Slots.scan_clean middle_clean

def buildWrites (p : Bases) (f : Fin u → ℕ) (side : Fin u → Bool) :=
  Slots.footprint p.home u ∪ footprint p (byHome f) side

/-- A physical home computation on resident ordered IDs followed immediately
by the original-order pass. Neither stage needs any initialized output. -/
theorem buildAndMiddle_exact (sp : CallerSpace w p src dst u)
    (width : ∀ i, (f i).size ≤ (w.env 0).width) (ord : Slots.Ordered f ys)
    (input : Groups.Input m src dst p.home f ys) (extra : Extra p side m) :
    Exact w buildAndMiddle m (17*u+8+ticks (byHome f) side) (buildWrites p f side)
      (Built p src dst f ys side) := by
  refine (Slots.scan_exact (sp.layout width) ord input).seq Finset.subset_union_left ?_
  intro v frame r
  exact (continue_exact sp (extra.build sp.toSpace frame) r).mono Finset.subset_union_right
    (fun _ _ h => h)

theorem buildAndMiddle_run (sp : CallerSpace w p src dst u)
    (width : ∀ i, (f i).size ≤ (w.env 0).width) (ord : Slots.Ordered f ys)
    (input : Groups.Input m src dst p.home f ys) (extra : Extra p side m) :
    Runs w buildAndMiddle m (70*u+21) (buildWrites p f side) (Built p src dst f ys side) :=
  (buildAndMiddle_exact sp width ord input extra).runs.mono (Finset.Subset.refl _)
    (by have := (ticks_le (byHome f) side).trans (linear u); omega) (fun _ _ h => h)

end CVPRelease.Middle
