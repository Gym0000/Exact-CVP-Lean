import ExactCVP.ReleaseLayerJoinCode

/-! # Frames shared by the two callers -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem

namespace CVPRelease.LayerJoin
open RouteKeysRAM (Table)

variable {W : Window} {a : Table} {p : Buffers} {N B h c t : ℕ} {m v : Mem}
  {E F : Finset ℕ} {xs : List (Fin a.u)}

/-- Addresses protected even across the nested sort, scans and emission. -/
def protectedAt (a : Table) (q : ℕ) : Prop :=
  (100 ≤ q ∧ q < 120) ∨ q = 207 ∨ q = 209 ∨ q = 221 ∨ q ∈ RouteKeysRAM.sources a

def Free (a : Table) (E : Finset ℕ) : Prop := ∀ q, protectedAt a q → q ∉ E

def Preserved (a : Table) (m v : Mem) : Prop := ∀ q, protectedAt a q → v q = m q

theorem Free.union (l : Free a E) (r : Free a F) : Free a (E ∪ F) :=
  fun q h => fun hit => (Finset.mem_union.mp hit).elim (l q h) (r q h)

theorem Free.keep (f : Free a E) (fr : SameOutside E m v) : Preserved a m v :=
  fun q h => fr q (f q h)

theorem protected_cases {q : ℕ} (h : protectedAt a q) :
    ((100 ≤ q ∧ q < 120) ∨ q = 207 ∨ q = 209 ∨ q = 221) ∨ q ∈ RouteKeysRAM.sources a := by
  unfold protectedAt at h
  tauto

theorem low_free (l : RouteKeysRAM.Layout a W) : Free a (rg 210 10) := by
  intro q h
  rw [mem_rg]
  rcases protected_cases h with low | high
  · omega
  · have := l.source_high high
    omega

def argRegs := rg 210 9

theorem args_free (l : RouteKeysRAM.Layout a W) : Free a argRegs :=
  fun q h bad => low_free l q h (rg_mono (by decide : 9 ≤ 10) bad)

theorem save_free (l : RouteKeysRAM.Layout a W) : Free a {219} := by
  intro q h bad
  exact low_free l q h (by rw [Finset.mem_singleton] at bad; subst q; decide)

theorem Preserved.input (f : Preserved a m v) (h : RouteKeysRAM.Input a m) :
    RouteKeysRAM.Input a v := by
  have bank (q : ℕ) (lo : 100 ≤ q) (hi : q < 120) := f q (.inl ⟨lo,hi⟩)
  have src (q : ℕ) (hq : q ∈ RouteKeysRAM.sources a) := f q (.inr (.inr (.inr (.inr hq))))
  refine ⟨⟨(bank _ (by decide) (by decide)).trans h.dim,
    (bank _ (by decide) (by decide)).trans h.cols,
    (bank _ (by decide) (by decide)).trans h.level,
    (bank _ (by decide) (by decide)).trans h.rows,
    (bank _ (by decide) (by decide)).trans h.src,
    (bank _ (by decide) (by decide)).trans h.mat,
    (bank _ (by decide) (by decide)).trans h.paths,
    (bank _ (by decide) (by decide)).trans h.tmp,
    (bank _ (by decide) (by decide)).trans h.keys,
    (bank _ (by decide) (by decide)).trans h.flags⟩,?_,?_,?_⟩
  · intro i j
    exact (src _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Edge.row_mem a.src i j)))).trans (h.coeff i j)
  · intro i j
    exact (src _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Edge.row_mem a.mat i j)))).trans (h.entry i j)
  · intro i
    exact (src _ (Finset.mem_union_right _ (RouteKeysRAM.mem_column _ i))).trans (h.pathsAt i)

theorem Preserved.args (f : Preserved a m v) (h : Descriptors p N m) : Descriptors p N v :=
  ⟨(f _ (.inl (by decide))).trans h.outX, (f _ (.inl (by decide))).trans h.outR,
    (f _ (.inl (by decide))).trans h.divisor, (f _ (.inr (.inr (.inl rfl)))).trans h.hits,
    (f _ (.inr (.inr (.inr (.inl rfl))))).trans h.temp⟩

theorem Entry.save (h : Entry a p N xs m) (l : RootSpace W a p N B)
    (fr : SameOutside {219} m v) : Entry a p N xs v := by
  have kept := (save_free l.keys).keep fr
  refine ⟨kept.input h.input,kept.args h.args,(fr 201 (by decide)).trans h.stream.ptr,
    (fr 207 (by decide)).trans h.stream.table,h.stream.perm,wordsAt_frame h.stream.words fr ?_⟩
  have high := l.scan.idHigh
  rw [Finset.disjoint_singleton_left, mem_rg]
  omega

/-- Restrict the emitter's capacity certificate to the actual number produced. -/
theorem Space.restrict (l : Space W a p N c t) (hc : h ≤ c) :
    EmitPairs.Layout W (p.emit a) a.u a.n h := by
  have x := Nat.mul_le_mul_right a.n hc
  have k := Nat.mul_le_mul_left 3 hc
  have e := l.emit
  refine ⟨e.xHigh,e.rHigh,e.hitsHigh,e.outXHigh,e.outRHigh,e.xEnd,e.rEnd,
    (Nat.add_le_add_left k _).trans e.hitsEnd,(Nat.add_le_add_left x _).trans e.outXEnd,
    (Nat.add_le_add_left hc _).trans e.outREnd,?_,e.dest.mono (rg_mono x) (rg_mono hc)⟩
  exact e.separate.mono (Finset.union_subset_union (Finset.Subset.refl _) (rg_mono k))
    (Finset.union_subset_union (rg_mono x) (rg_mono hc))

theorem Space.emit_free (l : Space W a p N c t) (hc : h ≤ c) :
    Free a (EmitPairs.writes (p.emit a) a.n h) := by
  intro q hq
  rcases protected_cases hq with low | high
  · exact (l.restrict hc).reg (by omega) (by omega)
  · have top := l.keys.source_high high
    intro hit
    rcases Finset.mem_union.mp hit with reg | out
    · rw [EmitPairs.mem_regs] at reg
      omega
    · have sub : EmitPairs.outputs (p.emit a) a.n h ⊆ EmitPairs.outputs (p.emit a) a.n c :=
        Finset.union_subset_union (rg_mono (Nat.mul_le_mul_right _ hc)) (rg_mono hc)
      exact Finset.disjoint_right.mp l.apartInput high (Finset.mem_union_right _ (sub out))

theorem Space.payload (l : Space W a p N c t) :
    EmitPairs.payload a.coeffBits a.pathBits (2*N) ≤ W.width := by
  have wide := l.keys.wide
  unfold Table.width Table.radixBits at wide
  rw [EmitPairs.payload_eq]
  exact max_le (by omega) (max_le (by omega) l.divFit)

end CVPRelease.LayerJoin
