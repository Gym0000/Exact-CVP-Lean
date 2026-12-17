import ExactCVP.ReleaseMiddleCaller

/-!
# Optional end-to-end caller

The radix sorter may begin with any permutation of the original IDs.
The middle phase has the same output for all these permutations. The
combined cost separates the bit-dependent radix work from both linear scans.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Middle

open Chronology
open Slots (Exact)

variable {w : Window} {u src dst bitsN : ℕ} {p : Bases} {m v : Memory}
    {f : Fin u → ℕ} {side : Fin u → Bool} {xs ys : List (Fin u)}

variable {P : Program} {z : State} {L : ℕ}

def sortAndMiddle : Text := .seq Radix.sortIDs buildAndMiddle

theorem sortAndMiddle_clean : coinFree (lowered sortAndMiddle) = true :=
  coinFree_seq Radix.sortIDs_clean buildAndMiddle_clean

def sortWrites (p : Bases) (dst : ℕ) (f : Fin u → ℕ) (side : Fin u → Bool) :=
  Radix.sortWrites dst u ∪ buildWrites p f side

/-- Reuse the sorted buffer after the middle pass, including the stable
order of equal keys in the permutation at entry. -/
theorem Built.slice (r : Built p src dst f (Radix.passes f xs bitsN) side m)
    (i : Fin u) :
    Slots.multiplicity f (f i) = (xs.filter fun j => f j == f i).length ∧
    WordsAt m (dst+Slots.home f i) (Radix.encode (xs.filter fun j => f j == f i)) :=
  r.dictionary.stable_slice (Radix.passes_stable f xs bitsN) i

theorem sortAndMiddle_perm_run (sp : CallerSpace w p src dst u)
    (width : bitsN < (w.env 0).width) (bound : ∀ i, f i < 2^bitsN)
    (wide : Radix.PairFits w u) (args : Radix.Args m src dst u 1)
    (keys : Pilot.B.KeysAt m src f) (perm : xs.Perm (List.finRange u))
    (ids : WordsAt m dst (Radix.encode xs)) (counter : m 206 = (bitsN : ℤ))
    (ptr : m 207 = (p.home : ℤ)) (extra : Extra p side m) :
    Runs w sortAndMiddle m (bitsN*(65*u+27)+70*u+24) (sortWrites p dst f side)
      (Built p src dst f (Radix.passes f xs bitsN) side) := by
  have len := perm.length_eq.trans List.length_finRange
  have lay := sp.radix width
  have start := Radix.sortIDs_run lay bound wide args keys len ids counter
  rw [show bitsN*(65*u+27)+70*u+24 = (bitsN*(65*u+27)+3)+(70*u+21) by omega]
  refine start.seq ?_
  intro v frame r
  have high := sp.idHigh
  have ptr' := (frame _ (by
    simp only [Radix.sortWrites, Finset.mem_insert, Radix.mem_writes]
    omega)).trans ptr
  have input : Groups.Input v src dst p.home f (Radix.passes f xs bitsN) :=
    ⟨r.saved.args.source,r.saved.args.dest,r.saved.args.rows,ptr',r.saved.keys,r.output⟩
  exact buildAndMiddle_run sp (lay.fits bound).keys ⟨r.perm.trans perm,r.ordered⟩
    input (extra.sort sp frame)

theorem sortAndMiddle_run (sp : CallerSpace w p src dst u)
    (width : bitsN < (w.env 0).width) (bound : ∀ i, f i < 2^bitsN)
    (wide : Radix.PairFits w u) (args : Radix.Args m src dst u 1)
    (keys : Pilot.B.KeysAt m src f) (ids : WordsAt m dst (Radix.encode (List.finRange u)))
    (counter : m 206 = (bitsN : ℤ)) (ptr : m 207 = (p.home : ℤ)) (extra : Extra p side m) :
    Runs w sortAndMiddle m (bitsN*(65*u+27)+70*u+24) (sortWrites p dst f side)
      (Built p src dst f (Radix.passes f (List.finRange u) bitsN) side) :=
  sortAndMiddle_perm_run sp width bound wide args keys (List.Perm.refl _) ids counter ptr extra

theorem buildAndMiddle_placed (sp : CallerSpace w p src dst u)
    (width : ∀ i, (f i).size ≤ (w.env 0).width) (ord : Slots.Ordered f ys)
    (input : Groups.Input z.mem src dst p.home f ys) (extra : Extra p side z.mem)
    (live : z.halted = false) (atPC : At P z.pc (fragment ctl (lowered buildAndMiddle) z.pc))
    (limit : z.pc+(lowered buildAndMiddle).size ≤ L) :
    ∃ r, Groups.Returned w L P z buildAndMiddle (17*u+8+ticks (byHome f) side)
      (buildWrites p f side) (Built p src dst f ys side) r (17*u+8+ticks (byHome f) side) :=
  (buildAndMiddle_exact sp width ord input extra).placed live atPC limit

theorem sortAndMiddle_placed (sp : CallerSpace w p src dst u)
    (width : bitsN < (w.env 0).width) (bound : ∀ i, f i < 2^bitsN)
    (wide : Radix.PairFits w u) (args : Radix.Args z.mem src dst u 1)
    (keys : Pilot.B.KeysAt z.mem src f) (perm : xs.Perm (List.finRange u))
    (ids : WordsAt z.mem dst (Radix.encode xs)) (counter : z.mem 206 = (bitsN : ℤ))
    (ptr : z.mem 207 = (p.home : ℤ)) (extra : Extra p side z.mem)
    (live : z.halted = false) (atPC : At P z.pc (fragment ctl (lowered sortAndMiddle) z.pc))
    (limit : z.pc+(lowered sortAndMiddle).size ≤ L) :
    ∃ r k, Groups.Returned w L P z sortAndMiddle (bitsN*(65*u+27)+70*u+24)
      (sortWrites p dst f side) (Built p src dst f (Radix.passes f xs bitsN) side) r k :=
  Groups.placed (sortAndMiddle_perm_run sp width bound wide args keys perm ids counter ptr extra)
    live atPC limit

end CVPRelease.Middle
