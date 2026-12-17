import ExactCVP.ReleaseLayerJoinAddress

/-!
# Capacity-only write sets for callers

The exact scan footprint mentions the mathematical output. This larger
frame is determined entirely by the header, buffer bases and capacities.
It can be used before choosing the rows or learning the number of hits.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem

namespace CVPRelease.LayerJoin
open RouteKeysRAM (Table)

def scanArena (p : Buffers) (u c t : ℕ) :=
  Radix.sortWrites p.ids u ∪ (Slots.writes p.home u ∪
    (rg p.temp t ∪ rg p.hits (3*c)))

def middleArena (a : Table) (p : Buffers) :=
  (RouteKeysRAM.writes a ∪
    (scanArena p a.u a.u (2*a.u) ∪ Middle.regs)) ∪ afterWrites a p a.u

def rootArena (a : Table) (p : Buffers) (B : ℕ) :=
  {219} ∪ ((RouteKeysRAM.writes a ∪
    (scanArena p a.u B (4*a.u) ∪ RootPass.regs)) ∪ afterWrites a p B)

variable {W : Window} {a : Table} {p : Buffers} {N B h c : ℕ} {m : Mem}
  {xs : List (Fin a.u)}

theorem after_subset (le : h ≤ c) : afterWrites a p h ⊆ afterWrites a p c :=
  Finset.union_subset_union (Finset.Subset.refl _)
    (Finset.union_subset_union (Finset.Subset.refl _)
      (Finset.union_subset_union (rg_mono (Nat.mul_le_mul_right _ le)) (rg_mono le)))

private theorem scan_subset {u t : ℕ} {S R : Finset ℕ}
    (sub : S ⊆ R ∪ rg p.temp t ∪ rg p.hits (3*c)) :
    Radix.sortWrites p.ids u ∪ (Slots.footprint p.home u ∪ S) ⊆ scanArena p u c t ∪ R := by
  intro q hq
  simp only [scanArena,Finset.mem_union] at hq ⊢
  rcases hq with radix | home | scan
  · exact .inl (.inl radix)
  · exact .inl (.inr (.inl (Slots.footprint_sub home)))
  · have hit := sub scan
    simp only [Finset.mem_union] at hit
    rcases hit with (reg | tmp) | out
    · exact .inr reg
    · exact .inl (.inr (.inr (.inl tmp)))
    · exact .inl (.inr (.inr (.inr out)))

theorem middle_subset (a : Table) (p : Buffers) : middleWrites a p ⊆ middleArena a p :=
  Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl (RouteKeysRAM.writes a))
    (scan_subset (p := p) (u := a.u) (c := a.u) (t := 2*a.u) (R := Middle.regs)
      (Middle.footprint_sub (p := p.scan a) (a := Middle.byHome a.key) (side := a.side))))
    (after_subset (a := a) (p := p) (hits_le a))

theorem root_subset (a : Table) (p : Buffers) (B : ℕ) : rootWrites a p B ⊆ rootArena a p B :=
  Finset.union_subset_union (Finset.Subset.refl {219}) (Finset.union_subset_union
    (Finset.union_subset_union (Finset.Subset.refl (RouteKeysRAM.writes a))
      (scan_subset (p := p) (u := a.u) (c := B) (t := 4*a.u) (R := RootPass.regs)
        (RootPass.footprint_sub (p := p.scan a) (a := Middle.byHome a.key) (side := a.side)
          (B := B))))
    (after_subset (a := a) (p := p) (topHits_le a B)))

theorem middle_capacity (l : MiddleSpace W a p N) (h : Entry a p N xs m) :
    Runs W middle m (middleTicks a) (middleArena a p) (MiddleResult a p N m) :=
  (middle_run l h).mono (middle_subset a p) le_rfl (fun _ _ r => r)

theorem root_capacity (l : RootSpace W a p N B) (h : Entry a p N xs m)
    (quota : m 204 = (B : ℤ)) (level : a.j = 0) :
    Runs W root m (rootTicks a B) (rootArena a p B) (RootResult a p N B m) :=
  (root_run l h quota level).mono (root_subset a p B) le_rfl (fun _ _ r => r)

end CVPRelease.LayerJoin
