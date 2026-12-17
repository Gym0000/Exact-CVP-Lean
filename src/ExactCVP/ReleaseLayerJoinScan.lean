import ExactCVP.ReleaseLayerJoinAdapter

/-!
# Protection through key generation, sorting and chronological scans

The exact producer footprints use the occupied part of each hit buffer.
The separation proof uses the larger allocation from the entry layout.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem

namespace CVPRelease.LayerJoin
open RouteKeysRAM (Table)

variable {W : Window} {a : Table} {p : Buffers} {N B h c t q : ℕ}

noncomputable def beforeMiddle (a : Table) (p : Buffers) :=
  RouteKeysRAM.writes a ∪ Middle.sortWrites (p.scan a) p.ids a.key a.side

noncomputable def beforeRoot (a : Table) (p : Buffers) (B : ℕ) :=
  RouteKeysRAM.writes a ∪ RootPass.sortWrites (p.scan a) p.ids a.key a.side B

def afterWrites (a : Table) (p : Buffers) (h : ℕ) :=
  argRegs ∪ EmitPairs.writes (p.emit a) a.n h

noncomputable def middleWrites (a : Table) (p : Buffers) :=
  beforeMiddle a p ∪ afterWrites a p (hits a).length

noncomputable def rootWrites (a : Table) (p : Buffers) (B : ℕ) :=
  {219} ∪ (beforeRoot a p B ∪ afterWrites a p (topHits a B).length)

/-- The additional protected cell is needed only between the two quota reads. -/
private def guarded (a : Table) (q : ℕ) := protectedAt a q ∨ q = 219

private theorem addresses (l : RouteKeysRAM.Layout a W) (ok : guarded a q) :
    ((100 ≤ q ∧ q < 120) ∨ q = 207 ∨ q = 209 ∨ q = 221 ∨ q = 219) ∨ 256 < q := by
  rcases ok with ok | rfl
  · rcases protected_cases ok with h | h
    · omega
    · exact .inr (l.source_high h)
  · omega

private theorem keys_avoid (l : RouteKeysRAM.Layout a W) (ok : guarded a q) :
    q ∉ RouteKeysRAM.writes a := by
  rcases ok with ok | rfl
  · rcases protected_cases ok with h | h
    · exact l.caller (by omega) (by rw [RouteKeysRAM.mem_regs]; omega)
    · exact l.protect h
  · exact l.caller (by decide) (by rw [RouteKeysRAM.mem_regs]; decide)

private theorem work_avoid (l : Space W a p N c t) (ok : guarded a q)
    (idHigh : 256 < p.ids) (homeHigh : 256 < p.home)
    (hitHigh : 256 < p.hits) (tmpHigh : 256 < p.temp) : q ∉ work a p c t := by
  have low : q ≤ 256 ∨ q ∈ RouteKeysRAM.sources a := by
    rcases ok with ok | rfl
    · rcases protected_cases ok with h | h
      · exact .inl (by omega)
      · exact .inr h
    · exact .inl (by decide)
  rcases low with lo | src
  · simp only [work,Finset.mem_union,mem_rg]
    omega
  · exact fun hit => Finset.disjoint_right.mp l.apartInput src (Finset.mem_union_left _ hit)

private theorem dictionary_avoid (l : Space W a p N c t) (ok : guarded a q)
    (free : q ∉ work a p c t) :
    q ∉ Radix.sortWrites p.ids a.u ∧ q ∉ Slots.footprint p.home a.u := by
  have addr := addresses l.keys ok
  simp only [work,Finset.mem_union,mem_rg] at free
  constructor
  · simp only [Radix.sortWrites,Finset.mem_insert,Radix.mem_writes]
    omega
  · intro hit
    have hw := Slots.footprint_sub hit
    rw [Slots.mem_writes, Slots.mem_regs] at hw
    omega

theorem MiddleSpace.before_free (l : MiddleSpace W a p N) : Free a (beforeMiddle a p) := by
  intro q hq
  have ok : guarded a q := .inl hq
  have free := work_avoid l.toSpace ok (Nat.lt_trans (by decide) l.scan.idHigh)
    (Nat.lt_trans (by decide) l.scan.homeHigh) (Nat.lt_trans (by decide) l.scan.outHigh)
    (Nat.lt_trans (by decide) l.scan.tmpHigh)
  obtain ⟨ids,home⟩ := dictionary_avoid l.toSpace ok free
  rw [beforeMiddle,Middle.sortWrites,Middle.buildWrites]
  simp only [Finset.mem_union,not_or]
  refine ⟨keys_avoid l.keys ok,ids,home,?_⟩
  intro hit
  have hw := Middle.footprint_sub hit
  have addr := addresses l.keys ok
  simp only [Middle.mem_writes,Middle.mem_regs,Buffers.scan] at hw
  simp only [work,Finset.mem_union,mem_rg] at free
  omega

private theorem root_avoid (l : RootSpace W a p N B) (ok : guarded a q) :
    q ∉ beforeRoot a p B := by
  have free := work_avoid l.toSpace ok l.scan.idHigh l.scan.homeHigh l.scan.outHigh l.scan.tmpHigh
  obtain ⟨ids,home⟩ := dictionary_avoid l.toSpace ok free
  rw [beforeRoot,RootPass.sortWrites,RootPass.buildWrites]
  simp only [Finset.mem_union,not_or]
  refine ⟨keys_avoid l.keys ok,ids,home,?_⟩
  intro hit
  have hw := RootPass.footprint_sub hit
  have addr := addresses l.keys ok
  simp only [RootPass.mem_writes,RootPass.mem_regs,Buffers.scan] at hw
  simp only [work,Finset.mem_union,mem_rg] at free
  omega

theorem RootSpace.before_free (l : RootSpace W a p N B) : Free a (beforeRoot a p B) :=
  fun _ h => root_avoid l (.inl h)

theorem RootSpace.saved (l : RootSpace W a p N B) : 219 ∉ beforeRoot a p B :=
  root_avoid l (.inr rfl)

theorem Space.after_free (l : Space W a p N c t) (hc : h ≤ c) :
    Free a (afterWrites a p h) := (args_free l.keys).union (l.emit_free hc)

theorem MiddleSpace.free (l : MiddleSpace W a p N) : Free a (middleWrites a p) :=
  l.before_free.union (l.after_free (hits_le a))

theorem RootSpace.free (l : RootSpace W a p N B) : Free a (rootWrites a p B) :=
  (save_free l.keys).union (l.before_free.union (l.after_free (topHits_le a B)))

/-- The emitter does not change the remaining quota or either root cursor. -/
theorem Space.after_reg (l : Space W a p N c t) (hc : h ≤ c) (lo : 34 ≤ q) (hi : q < 210) :
    q ∉ afterWrites a p h := by
  rw [afterWrites, Finset.mem_union, argRegs, mem_rg]
  exact not_or.mpr ⟨by omega,(l.restrict hc).reg lo (by omega)⟩

end CVPRelease.LayerJoin
