import ExactCVP.ReleaseLayerInitMiddle

/-!
# Charging the root consumer by actual output

The existing capacity bound suffices for composition. Keeping the exact
scan clock until after composition gives a sharper estimate when the
quota is large and there are few pairs. The text and its physical quota
are unchanged.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem

namespace CVPRelease.LayerInit
open RouteKeysRAM (Table)
open LayerJoin (Buffers RootSpace Entry topHits beforeRoot rootBudget)

variable {W : Window} {a : Table} {p : Buffers} {N B : ℕ} {m : Mem} {xs : List (Fin a.u)}

theorem scan_ticks (a : Table) (B : ℕ) :
    17*a.u+8+RootPass.ticks (Middle.byHome a.key) a.side B ≤
      61*a.u+20*(topHits a B).length+26 := by
  obtain ⟨events,len,_,_⟩ := Chronology.rootPass_visits (Middle.byHome a.key) a.side B
  unfold RootPass.ticks LayerJoin.topHits
  omega

/-- Keep the quota B in all register and memory specifications. Only
the allowance for consumed partners changes. -/
theorem root_producer (l : RootSpace W a p N B) (h : Entry a p N xs m)
    (quota : m 204 = (B : ℤ)) :
    Runs W RouteKeysRAM.withRoot m (rootBudget a (topHits a B).length) (beforeRoot a p B)
      (RootPass.Built (p.scan a) a.keys p.ids a.key (Radix.passes a.key xs a.radixBits)
        a.side B) := by
  refine (RouteKeysRAM.table_run l.keys h.input).seq ?_
  intro v fr res
  have sp := l.scan
  have sep : Disjoint (RouteKeysRAM.targets a) (rg p.ids a.u) := by
    rw [RouteKeysRAM.targets,Finset.disjoint_union_left,Finset.disjoint_union_left]
    exact ⟨⟨apart_disjoint l.idTmp,apart_disjoint sp.keyId⟩,(apart_disjoint sp.idFlags).symm⟩
  have ready := res.ready l.keys fr sp.idHigh sep h.stream
  have extra : RootPass.Extra (p.scan a) a.side B v :=
    res.rootExtra l.keys fr rfl h.args.hits h.args.temp quota
  have lay : Radix.Layout W a.keys p.ids a.u a.radixBits a.radixBits :=
    ⟨sp.keyHigh,sp.idHigh,sp.keyId,sp.keyEnd,sp.idEnd,l.keys.radix.le,l.keys.radix⟩
  have sort := Radix.sortIDs_run lay a.key_lt (RouteKeysRAM.pairs l.keys l.idsFit)
    ready.args res.keysAt (h.stream.perm.length_eq.trans List.length_finRange)
    ready.stream.words res.width
  rw [show a.radixBits*(65*a.u+27)+61*a.u+20*(topHits a B).length+29 =
    (a.radixBits*(65*a.u+27)+3)+(61*a.u+20*(topHits a B).length+26) by omega]
  refine sort.seq ?_
  intro y frame r
  have high := sp.idHigh
  have home := (frame 207 (by
    simp only [Radix.sortWrites,Finset.mem_insert,Radix.mem_writes]
    omega)).trans ready.stream.table
  have data : Groups.Input y a.keys p.ids p.home a.key (Radix.passes a.key xs a.radixBits) :=
    ⟨r.saved.args.source,r.saved.args.dest,r.saved.args.rows,home,r.saved.keys,r.output⟩
  have scan := RootPass.buildAndRoot_exact sp (lay.fits a.key_lt).keys
    ⟨r.perm.trans h.stream.perm,r.ordered⟩ data (extra.sort sp frame)
  exact scan.runs.mono (Finset.Subset.refl _) (scan_ticks a B) (fun _ _ value => value)

/-- The exact suffix, save instruction pair and all later observations
are inherited from LayerJoin.RootPath. -/
theorem root_consumer (l : RootSpace W a p N B) (h : Entry a p N xs m)
    (quota : m 204 = (B : ℤ)) (level : a.j = 0) :
    Runs W LayerJoin.root m (LayerJoin.rootTicks a (topHits a B).length)
      (LayerJoin.rootWrites a p B) (LayerJoin.RootResult a p N B m) := by
  obtain ⟨s,store,initial,sf,sw⟩ := LayerJoin.save_exact l.keys.room l.scan.quota quota
  have start := h.save l sf
  obtain ⟨u,k,steps,le,built,fr,pre⟩ := root_producer l start ((sf 204 (by decide)).trans quota)
  have kept := l.before_free.keep fr
  have input := kept.input start.input
  have left : u 204 = ((B-(topHits a B).length : ℕ) : ℤ) := by
    rw [LayerJoin.topHits,← (Chronology.rootPass_visits (Middle.byHome a.key) a.side B).2.1]
    exact built.result.quota
  have moves := LayerJoin.rootAdapter_exact l input (kept.args start.args)
    ((fr 219 l.saved).trans initial) left
  obtain ⟨y,v,suffix⟩ := LayerJoin.finish (hs := topHits a B) l.toSpace
    (LayerJoin.topHits_le a B) input built.result.out moves
  have loose : k ≤ rootBudget a B := by
    have := LayerJoin.topHits_le a B
    unfold rootBudget at le ⊢
    omega
  have path : LayerJoin.RootPath W a p N B xs m s u y v k :=
    ⟨⟨store,sf,sw⟩,initial,⟨steps,fr,pre⟩,loose,built,suffix⟩
  have cost : LayerJoin.rootSteps a B k ≤ LayerJoin.rootTicks a (topHits a B).length :=
    Nat.add_le_add_left (Nat.add_le_add_right le _) _
  exact ⟨v,_,path.exact.steps,cost,path.result l h quota level,path.exact.frame,path.exact.writes⟩

end CVPRelease.LayerInit
