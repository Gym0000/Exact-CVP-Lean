import ExactCVP.ReleaseRootPassBuild

/-! Optional upstream radix sorting on any permutation of the original IDs. -/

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

variable {src dst L : ℕ} {xs : List (Fin u)} {P : Program} {s : State}

theorem Extra.sort (h : Extra p side B m) (sp : CallerSpace w p src dst u B)
    (fr : SameOutside (Radix.sortWrites dst u) m v) : Extra p side B v := by
  have low := sp.idHigh
  have high := sp.flagsHigh
  have sep := sp.idFlags
  unfold apart at sep
  have reg (q : ℕ) (lo : 208 ≤ q) (hi : q ≤ 221) : v q = m q :=
    fr _ (by simp only [Radix.sortWrites, Finset.mem_insert, Radix.mem_writes]; omega)
  exact ⟨⟨(reg _ (by decide) (by decide)).trans h.flags,
    (reg _ (by decide) (by decide)).trans h.out,
    (reg _ (by decide) (by decide)).trans h.tmp,
    fun i => (fr _ (by simp only [Radix.sortWrites, Finset.mem_insert, Radix.mem_writes]
                       omega)).trans (h.bits i)⟩,
    (fr _ (by simp only [Radix.sortWrites, Finset.mem_insert, Radix.mem_writes]; omega)).trans
      h.quota⟩

def sortAndRoot : Text := .seq Radix.sortIDs buildAndRoot

theorem sortAndRoot_clean : coinFree (lowered sortAndRoot) = true := rfl

def sortWrites (p : Bases) (dst : ℕ) (f : Fin u → ℕ) (side : Fin u → Bool) (B : ℕ) :=
  Radix.sortWrites dst u ∪ buildWrites p f side B

theorem Built.slice (h : Built p src dst f (Radix.passes f xs b) side B m) (i : Fin u) :
    WordsAt m (dst+Slots.home f i) (Radix.encode (xs.filter fun j => f j == f i)) := by
  rw [← Radix.passes_stable f xs b, ← h.partition.ordered.slice]
  apply Radix.ids_iff.mp
  intro j hj
  simp only [List.length_take, List.length_drop] at hj
  have lt : Slots.home f i+j < (Radix.passes f xs b).length := by unfold Slots.home; omega
  rw [Nat.add_assoc,Radix.ids_iff.mpr h.ids _ lt,List.getElem_take,List.getElem_drop]
  rfl

theorem sortAndRoot_run (sp : CallerSpace w p src dst u B)
    (width : b < (w.env 0).width) (bound : ∀ i, f i < 2^b)
    (wide : Radix.PairFits w u) (args : Radix.Args m src dst u 1)
    (keys : Pilot.B.KeysAt m src f) (perm : xs.Perm (List.finRange u))
    (ids : WordsAt m dst (Radix.encode xs)) (counter : m 206 = (b : ℤ))
    (ptr : m 207 = (p.home : ℤ)) (extra : Extra p side B m) :
    Runs w sortAndRoot m (b*(65*u+27)+61*u+20*B+29) (sortWrites p dst f side B)
      (Built p src dst f (Radix.passes f xs b) side B) := by
  have len := perm.length_eq.trans List.length_finRange
  have lay : Radix.Layout w src dst u b b :=
    ⟨sp.keyHigh,sp.idHigh,sp.keyId,sp.keyEnd,sp.idEnd,width.le,width⟩
  have start := Radix.sortIDs_run lay bound wide args keys len ids counter
  rw [show b*(65*u+27)+61*u+20*B+29 = (b*(65*u+27)+3)+(61*u+20*B+26) by omega]
  refine start.seq ?_
  intro v frame r
  have high := sp.idHigh
  have ptr' := (frame _ (by
    simp only [Radix.sortWrites, Finset.mem_insert, Radix.mem_writes]
    omega)).trans ptr
  have input : Groups.Input v src dst p.home f (Radix.passes f xs b) :=
    ⟨r.saved.args.source,r.saved.args.dest,r.saved.args.rows,ptr',r.saved.keys,r.output⟩
  exact buildAndRoot_run sp (lay.fits bound).keys ⟨r.perm.trans perm,r.ordered⟩
    input (extra.sort sp frame)

theorem sortAndRoot_placed (sp : CallerSpace w p src dst u B)
    (width : b < (w.env 0).width) (bound : ∀ i, f i < 2^b)
    (wide : Radix.PairFits w u) (args : Radix.Args s.mem src dst u 1)
    (keys : Pilot.B.KeysAt s.mem src f) (perm : xs.Perm (List.finRange u))
    (ids : WordsAt s.mem dst (Radix.encode xs)) (counter : s.mem 206 = (b : ℤ))
    (ptr : s.mem 207 = (p.home : ℤ)) (extra : Extra p side B s.mem)
    (live : s.halted = false) (atPC : At P s.pc (fragment ctl (lowered sortAndRoot) s.pc))
    (limit : s.pc+(lowered sortAndRoot).size ≤ L) :
    ∃ z t, Groups.Returned w L P s sortAndRoot (b*(65*u+27)+61*u+20*B+29)
      (sortWrites p dst f side B) (Built p src dst f (Radix.passes f xs b) side B) z t :=
  Groups.placed (sortAndRoot_run sp width bound wide args keys perm ids counter ptr extra)
    live atPC limit

end CVPRelease.RootPass
