import ExactCVP.ReleaseRootPassPlaced

/-! Direct composition with the ordered dictionary scan. No argument reloads. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.RootPass

open Chronology
open Slots (Exact)
open Middle (Bases byHome slot)

variable {w : Window} {u B b k j n : ℕ} {p : Bases} {m v : Memory}
    {a : Layout u} {side : Fin u → Bool} {f : Fin u → ℕ}
    {i l x y : Fin u} {d e : Bool} {hs : List (Hit u)}

variable {src dst L : ℕ} {ys xs : List (Fin u)} {P : Program} {s z : State}

/-- Arguments that accompany the dictionary builder. -/
structure Extra (p : Bases) (side : Fin u → Bool) (B : ℕ) (m : Memory) : Prop
    extends Middle.Extra p side m where
  quota : m 204 = (B : ℤ)

theorem Extra.build (h : Extra p side B m) (sp : Space w p u B)
    (fr : SameOutside (Slots.footprint p.home u) m v) : Extra p side B v := by
  have low := sp.homeHigh
  have high := sp.flagsHigh
  have sep := sp.sources
  unfold apart at sep
  have keep := fr.mono Slots.footprint_sub
  have reg (q : ℕ) (lo : 204 ≤ q) (hi : q ≤ 221) : v q = m q :=
    keep _ (by rw [Slots.mem_writes, Slots.mem_regs]; omega)
  exact ⟨⟨(reg _ (by decide) (by decide)).trans h.flags,
    (reg _ (by decide) (by decide)).trans h.out,
    (reg _ (by decide) (by decide)).trans h.tmp,
    fun i => (keep _ (by rw [Slots.mem_writes, Slots.mem_regs]; omega)).trans (h.bits i)⟩,
    (reg _ (by decide) (by decide)).trans h.quota⟩

theorem from_slots (extra : Extra p side B m) (dict : Slots.Result src dst p.home f ys m) :
    Input p (byHome f) side B m :=
  ⟨⟨extra.toExtra,dict.saved.table,dict.stored⟩,dict.saved.rows,extra.quota⟩

theorem after_slots_run (sp : Space w p u B) (extra : Extra p side B m)
    (dict : Slots.Result src dst p.home f ys m) :
    Runs w root m (budget u B) (footprint p (byHome f) side B) (Result p (byHome f) side B) :=
  partition_run dict.partition sp (from_slots extra dict)

/-- The caller parks the original keys and sorted order outside the new
work area for the entire root pass. -/
structure CallerSpace (w : Window) (p : Bases) (src dst u B : ℕ) : Prop
    extends Space w p u B where
  keyHigh : 256 < src
  idHigh : 256 < dst
  keyEnd : src+u ≤ w.hi
  idEnd : dst+u ≤ w.hi
  keyId : apart src u dst u
  keyHome : apart src u p.home u
  idHome : apart dst u p.home u
  keyFlags : apart src u p.flags u
  idFlags : apart dst u p.flags u
  keyTmp : apart src u p.tmp (4*u)
  idTmp : apart dst u p.tmp (4*u)
  keyOut : apart src u p.out (3*B)
  idOut : apart dst u p.out (3*B)

theorem CallerSpace.layout (sp : CallerSpace w p src dst u B)
    (width : ∀ i, (f i).size ≤ (w.env 0).width) : Slots.Layout w src dst p.home f :=
  ⟨⟨sp.homeHigh,sp.homeEnd,sp.keyHome,sp.idHome⟩,sp.keyHigh,sp.idHigh,sp.keyEnd,sp.idEnd,width⟩

theorem CallerSpace.protect (sp : CallerSpace w p src dst u B) :
    Disjoint (writes p u B) (rg src u ∪ rg dst u) := by
  have kh := sp.keyHigh
  have dh := sp.idHigh
  have kt := sp.keyTmp
  have dt := sp.idTmp
  have ko := sp.keyOut
  have do' := sp.idOut
  unfold apart at kt dt ko do'
  apply Finset.disjoint_left.mpr
  intro q hq src
  rw [mem_writes,mem_regs] at hq
  simp only [Finset.mem_union,mem_rg] at src
  omega

structure Built (p : Bases) (src dst : ℕ) (f : Fin u → ℕ) (ys : List (Fin u))
    (side : Fin u → Bool) (B : ℕ) (m : Memory) : Prop where
  result : Result p (byHome f) side B m
  keys : Pilot.B.KeysAt m src f
  ids : WordsAt m dst (Radix.encode ys)
  partition : Slots.Partition f ys (Slots.home f)

theorem keep_dictionary (sp : CallerSpace w p src dst u B)
    (dict : Slots.Result src dst p.home f ys m) (fr : SameOutside (footprint p (byHome f) side B) m v)
    (res : Result p (byHome f) side B v) : Built p src dst f ys side B v := by
  obtain ⟨keys,ids⟩ := Finset.disjoint_union_right.mp sp.protect
  have keep := fr.mono footprint_sub
  refine ⟨res,?_,wordsAt_frame dict.saved.ids keep ?_,dict.partition⟩
  · intro i
    have inside : src+i.val ∈ rg src u := mem_rg.mpr ⟨by omega,by omega⟩
    exact (keep _ (fun h => Finset.disjoint_left.mp keys h inside)).trans (dict.saved.keys i)
  · simpa only [Radix.encode,List.length_map,dict.ordered.length] using ids

def buildAndRoot : Text := .seq Slots.scan root

theorem buildAndRoot_clean : coinFree (lowered buildAndRoot) = true := rfl

def buildWrites (p : Bases) (f : Fin u → ℕ) (side : Fin u → Bool) (B : ℕ) :=
  Slots.footprint p.home u ∪ footprint p (byHome f) side B

theorem buildAndRoot_exact (sp : CallerSpace w p src dst u B)
    (width : ∀ i, (f i).size ≤ (w.env 0).width) (ord : Slots.Ordered f ys)
    (input : Groups.Input m src dst p.home f ys) (extra : Extra p side B m) :
    Exact w buildAndRoot m (17*u+8+ticks (byHome f) side B) (buildWrites p f side B)
      (Built p src dst f ys side B) := by
  refine (Slots.scan_exact (sp.layout width) ord input).seq Finset.subset_union_left ?_
  intro v frame dict
  have data := from_slots (extra.build sp.toSpace frame) dict
  exact (root_exact sp.toSpace (of_partition dict.partition) data).mono Finset.subset_union_right
    (fun _ fr h => keep_dictionary sp dict fr h)

theorem buildAndRoot_run (sp : CallerSpace w p src dst u B)
    (width : ∀ i, (f i).size ≤ (w.env 0).width) (ord : Slots.Ordered f ys)
    (input : Groups.Input m src dst p.home f ys) (extra : Extra p side B m) :
    Runs w buildAndRoot m (61*u+20*B+26) (buildWrites p f side B) (Built p src dst f ys side B) := by
  have le := ticks_le (byHome f) side B
  unfold budget at le
  exact (buildAndRoot_exact sp width ord input extra).runs.mono (Finset.Subset.refl _)
    (by omega) (fun _ _ h => h)

end CVPRelease.RootPass
