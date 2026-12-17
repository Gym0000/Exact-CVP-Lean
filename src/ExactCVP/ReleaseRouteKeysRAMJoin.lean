import ExactCVP.ReleaseRouteKeysRAMPlaced

/-!
# Direct composition with Slots, Middle and RootPass

The ID permutation and the later passes' descriptors belong to these
optional clients only. The table builder itself needs neither IDs nor
any initialized high scratch. No argument moves occur at the joins.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, bits → mag, addressBits → addrBits

namespace CVPRelease.RouteKeysRAM

variable {a : Table} {W : Window} {s v : Mem} {ids home B : ℕ} {p : Middle.Bases}
    {xs : List (Fin a.u)}

/-- The incoming ID stream can have any order. -/
structure Stream (a : Table) (ids home : ℕ) (xs : List (Fin a.u)) (s : Mem) : Prop where
  ptr : s 201 = (ids : ℤ)
  table : s 207 = (home : ℤ)
  perm : xs.Perm (List.finRange a.u)
  words : WordsAt s ids (Radix.encode xs)

structure Ready (a : Table) (ids home : ℕ) (xs : List (Fin a.u)) (v : Mem) : Prop where
  result : Result a v
  args : Radix.Args v a.keys ids a.u 1
  stream : Stream a ids home xs v

theorem Result.ready (h : Result a v) (l : Layout a W) (fr : SameOutside (writes a) s v)
    (idHigh : 256 < ids) (sep : Disjoint (targets a) (rg ids a.u))
    (data : Stream a ids home xs s) : Ready a ids home xs v := by
  have id := (fr 201 (l.caller (by decide) (by rw [mem_regs]; decide))).trans data.ptr
  have dict := (fr 207 (l.caller (by decide) (by rw [mem_regs]; decide))).trans data.table
  refine ⟨h,⟨h.keys,id,h.count,h.unit⟩,id,dict,data.perm,wordsAt_frame data.words fr ?_⟩
  rw [Radix.encode,List.length_map,data.perm.length_eq,List.length_finRange,writes,
    Finset.disjoint_union_left]
  refine ⟨Finset.disjoint_left.mpr ?_,sep⟩
  intro q hq hit
  rw [mem_regs] at hq
  rw [mem_rg] at hit
  omega

theorem Result.extra (h : Result a v) (l : Layout a W) (fr : SameOutside (writes a) s v)
    (flags : p.flags = a.flags) (out : s 209 = (p.out : ℤ)) (tmp : s 221 = (p.tmp : ℤ)) :
    Middle.Extra p a.side v := by
  refine ⟨by rw [flags,h.flags],
    (fr 209 (l.caller (by decide) (by rw [mem_regs]; decide))).trans out,
    (fr 221 (l.caller (by decide) (by rw [mem_regs]; decide))).trans tmp,?_⟩
  rw [flags]
  exact h.flagsAt

theorem Result.rootExtra (h : Result a v) (l : Layout a W) (fr : SameOutside (writes a) s v)
    (flags : p.flags = a.flags) (out : s 209 = (p.out : ℤ)) (tmp : s 221 = (p.tmp : ℤ))
    (quota : s 204 = (B : ℤ)) : RootPass.Extra p a.side B v :=
  ⟨h.extra l fr flags out tmp,
    (fr 204 (l.caller (by decide) (by rw [mem_regs]; decide))).trans quota⟩

/-- A sufficient window for the in-place radix scatter. The extra width
is logarithmic in u and is not required by table_run. -/
theorem pairs (l : Layout a W) (wide : a.u.size ≤ W.width) : Radix.PairFits W a.u := by
  have addr : a.u.size ≤ addrBits W.hi := Nat.size_le_size l.count
  have bound := (Nat.size_le.mp (le_refl a.u.size)).le
  unfold Radix.PairFits
  refine (Nat.mul_le_mul bound bound).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  simp only [Window.env,Nat.max_zero]
  omega

def withSlots : Text := .seq text Slots.sortAndScan
def withMiddle : Text := .seq text Middle.sortAndMiddle
def withRoot : Text := .seq text RootPass.sortAndRoot

theorem withSlots_clean : coinFree (lowered withSlots) = true :=
  coinFree_seq clean Slots.sortAndScan_clean

theorem withMiddle_clean : coinFree (lowered withMiddle) = true :=
  coinFree_seq clean Middle.sortAndMiddle_clean

theorem withRoot_clean : coinFree (lowered withRoot) = true :=
  coinFree_seq clean RootPass.sortAndRoot_clean

/-- After the stable dictionary build the raw side words are still resident. -/
theorem slots_run (l : Layout a W) (h : Input a s) (data : Stream a ids home xs s)
    (high : 256 < ids) (last : ids+a.u ≤ W.hi)
    (idKey : apart a.keys a.u ids a.u) (idTmp : apart a.tmp a.n ids a.u)
    (idFlags : apart a.flags a.u ids a.u) (homeFlags : apart a.flags a.u home a.u)
    (sp : Slots.Space W a.keys ids home a.u) (wide : Radix.PairFits W a.u) :
    Runs W withSlots s (a.clock + (a.radixBits*(65*a.u+27)+17*a.u+11))
      (writes a ∪ Slots.sortWrites ids home a.u) (fun v =>
        Slots.SortedSlots a.keys ids home a.radixBits a.key xs v ∧
        Pilot.B.KeysAt v a.flags (fun i => (a.side i).toNat)) := by
  refine (table_run l h).seq ?_
  intro v f result
  have sep : Disjoint (targets a) (rg ids a.u) := by
    rw [targets,Finset.disjoint_union_left,Finset.disjoint_union_left]
    exact ⟨⟨apart_disjoint idTmp,apart_disjoint idKey⟩,apart_disjoint idFlags⟩
  have r := result.ready l f high sep data
  have lay : Radix.Layout W a.keys ids a.u a.radixBits a.radixBits :=
    ⟨l.keysHigh,high,idKey,l.keysEnd,last,l.radix.le,l.radix⟩
  apply (Slots.sortAndScan_perm_run lay a.key_lt wide sp r.args result.keysAt data.perm
    r.stream.words result.width r.stream.table).result
  intro y fr sorted
  refine ⟨sorted,fun i => (fr _ ?_).trans (result.flagsAt i)⟩
  have := l.flagsHigh
  unfold apart at idFlags homeFlags
  intro hit
  rcases Finset.mem_union.mp hit with sort | scan
  · simp only [Radix.sortWrites,Finset.mem_insert,Radix.mem_writes] at sort
    omega
  · have e := Slots.footprint_sub scan
    rw [Slots.mem_writes,Slots.mem_regs] at e
    omega

private theorem id_sep (flags : p.flags = a.flags) (key : apart a.keys a.u ids a.u)
    (fb : apart ids a.u p.flags a.u) (tmp : apart a.tmp a.n ids a.u) :
    Disjoint (targets a) (rg ids a.u) := by
  rw [flags] at fb
  rw [targets,Finset.disjoint_union_left,Finset.disjoint_union_left]
  exact ⟨⟨apart_disjoint tmp,apart_disjoint key⟩,(apart_disjoint fb).symm⟩

/-- Direct continuation with radix, Slots and the chronological middle pass. -/
theorem middle_run (l : Layout a W) (h : Input a s) (data : Stream a ids p.home xs s)
    (sp : Middle.CallerSpace W p a.keys ids a.u) (wide : Radix.PairFits W a.u)
    (idTmp : apart a.tmp a.n ids a.u) (flags : p.flags = a.flags)
    (out : s 209 = (p.out : ℤ)) (tmp : s 221 = (p.tmp : ℤ)) :
    Runs W withMiddle s (a.clock + (a.radixBits*(65*a.u+27)+70*a.u+24))
      (writes a ∪ Middle.sortWrites p ids a.key a.side)
      (Middle.Built p a.keys ids a.key (Radix.passes a.key xs a.radixBits) a.side) := by
  refine (table_run l h).seq ?_
  intro v f result
  have r := result.ready l f (Nat.lt_trans (by decide) sp.idHigh)
    (id_sep flags sp.keyId sp.idFlags idTmp) data
  exact Middle.sortAndMiddle_perm_run sp l.radix a.key_lt wide r.args result.keysAt data.perm
    r.stream.words result.width r.stream.table (result.extra l f flags out tmp)

/-- The clipped root pass receives the original quota unchanged. -/
theorem root_run (l : Layout a W) (h : Input a s) (data : Stream a ids p.home xs s)
    (sp : RootPass.CallerSpace W p a.keys ids a.u B) (wide : Radix.PairFits W a.u)
    (idTmp : apart a.tmp a.n ids a.u) (flags : p.flags = a.flags)
    (out : s 209 = (p.out : ℤ)) (tmp : s 221 = (p.tmp : ℤ)) (quota : s 204 = (B : ℤ)) :
    Runs W withRoot s (a.clock + (a.radixBits*(65*a.u+27)+61*a.u+20*B+29))
      (writes a ∪ RootPass.sortWrites p ids a.key a.side B)
      (RootPass.Built p a.keys ids a.key (Radix.passes a.key xs a.radixBits) a.side B) := by
  refine (table_run l h).seq ?_
  intro v f result
  have r := result.ready l f sp.idHigh (id_sep flags sp.keyId sp.idFlags idTmp) data
  exact RootPass.sortAndRoot_run sp l.radix a.key_lt wide r.args result.keysAt data.perm
    r.stream.words result.width r.stream.table (result.rootExtra l f flags out tmp quota)

#print axioms withSlots
#print axioms withMiddle
#print axioms withRoot

end CVPRelease.RouteKeysRAM
