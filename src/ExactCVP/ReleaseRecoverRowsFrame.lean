import ExactCVP.ReleaseRecoverRowsCode

/-! # Framing the saved inputs across search and recovery -/
namespace CVPRelease.RecoverRows

open Spec (Coeff)
open CVP.Checks.AVW.Vectors (TripleIndex)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits, Program → Prog, State → Cpu, run → runRAM
open Edge (ExactRun)

variable {a b c n q w pad : ℕ} {R : Twice.Tables n a b c} {h : Coeff n}
  {p : TripleIndex a b c} {m u : Mem} {W : Window}
variable {D : Arrays n a b q} {L : Bases}

variable {j base len : ℕ}

theorem Layout.high (l : Layout L pad n a b c q) : 265 ≤ pad :=
  l.dst.high.trans ((Nat.le_add_right ..).trans l.dst.bound)

theorem Layout.dim (l : Layout L pad n a b c q) : n ≤ pad :=
  (Nat.le_add_left ..).trans l.dst.bound

theorem Region.start (s : Region pad base len) : base ≤ pad :=
  (Nat.le_add_right ..).trans s.bound

theorem Region.row (s : Region pad base (a*n)) (i : Fin a) :
    Region pad (base + i.val*n) n := by
  have bound := s.bound
  have := Edge.row_end i n
  exact ⟨s.high.trans (Nat.le_add_right ..), by omega⟩

theorem Region.cell (s : Region pad base len) (i : Fin len) :
    265 ≤ base + i.val ∧ base + i.val < pad := by
  have := s.bound
  exact ⟨s.high.trans (Nat.le_add_right ..), by omega⟩

theorem Header.keep (hd : Header L n m) (same : ∀ i, 258 ≤ i → i ≤ 264 → u i = m i) :
    Header L n u :=
  ⟨(same _ le_rfl (by decide)).trans hd.dim, (same _ (by decide) (by decide)).trans hd.x,
    (same _ (by decide) (by decide)).trans hd.mid, (same _ (by decide) (by decide)).trans hd.diff,
    (same _ (by decide) (by decide)).trans hd.other, (same _ (by decide) (by decide)).trans hd.shift,
    (same _ (by decide) le_rfl).trans hd.dst⟩

theorem IDs.keep {f : Fin a → Fin q × Fin q} (ids : IDs m base f)
    (same : ∀ i, i ∈ rg base (a*2) → u i = m i) : IDs u base f := by
  intro i
  exact ⟨(same _ (by rw [mem_rg]; omega)).trans (ids i).1,
    (same _ (by rw [mem_rg]; omega)).trans (ids i).2⟩

theorem table_keep {X : Fin a → Coeff n} (src : Edge.TableAt m base X)
    (same : ∀ i, i ∈ rg base (a*n) → u i = m i) : Edge.TableAt u base X :=
  fun i j => (same _ (by have := Edge.flat_bound i j; rw [mem_rg]; omega)).trans (src i j)

theorem Resident.transport (r : Resident L D R h m) (lay : Layout L pad n a b c q)
    (head : ∀ i, 258 ≤ i → i ≤ 264 → u i = m i)
    (same : ∀ B k, InputRegion pad B k L.dst n → ∀ i, i ∈ rg B k → u i = m i) :
    Resident L D R h u :=
  ⟨r.header.keep head, table_keep r.x (same _ _ lay.x), r.mid.keep (same _ _ lay.mid),
   r.diff.keep (same _ _ lay.diff), table_keep r.other (same _ _ lay.other),
   fun i => (same _ _ lay.shift _ (by rw [mem_rg]; omega)).trans (r.shift i)⟩

theorem Resident.prior (r : Resident L D R h m) (lay : Layout L pad n a b c q)
    (prior : ∀ i, 257 ≤ i → i < pad → u i = m i) : Resident L D R h u := by
  apply r.transport lay
  · have := lay.high
    exact fun i lo hi => prior i (by omega) (by omega)
  · intro B k loc i hi
    have := loc.high
    have := loc.bound
    rw [mem_rg] at hi
    exact prior i (by omega) (by omega)

theorem Resident.keep (r : Resident L D R h m) (lay : Layout L pad n a b c q)
    (fr : SameOutside (writes L n) m u) : Resident L D R h u := by
  apply r.transport lay
  · have := lay.dst.high
    exact fun i lo hi => fr i (by rw [mem_writes]; omega)
  · intro B k loc i hi
    have := loc.high
    have free := Finset.disjoint_left.mp loc.free hi
    rw [mem_rg] at hi free
    exact fr i (by rw [mem_writes]; omega)

theorem preserve (lay : Layout L pad n a b c q) (fr : SameOutside (writes L n) m u) :
    u 111 = m 111 ∧ (∀ j, pad ≤ j → u j = m j) ∧
    (∀ F, pad ≤ F → Guest.Clean F m → Guest.Clean F u) ∧
    (∀ j, 141 ≤ j → j ≤ 145 → u j = m j) := by
  have := lay.dst.high
  have := lay.dst.bound
  have tail : ∀ j, pad ≤ j → u j = m j := fun j hj => fr j (by rw [mem_writes]; omega)
  exact ⟨fr 111 (by rw [mem_writes]; omega),tail,
    fun _ hf clean j hj => (tail j (hf.trans hj)).trans (clean j hj),
    fun j lo hi => fr j (by rw [mem_writes]; omega)⟩

theorem select_keep (lay : Layout L pad n a b c q) (fr : SameOutside (writes L n) m u)
    (s : Incumbent.TripleAt p m) : Incumbent.TripleAt p u := by
  have k := (preserve lay fr).2.2.2
  exact ⟨(k 142 (by decide) (by decide)).trans s.x, (k 143 (by decide) (by decide)).trans s.y,
    (k 144 (by decide) (by decide)).trans s.z⟩

/-- Only these bounds are used by the instruction proofs. -/
structure Room (W : Window) (pad q c w : ℕ) : Prop where
  top : pad ≤ W.hi
  ids : q ≤ W.hi
  index : c ≤ W.hi
  data : w+5 ≤ (W.env 0).width

theorem room (pad q c w : ℕ) : Room (window pad q c w) pad q c w := by
  constructor <;> simp only [window, Window.env] <;> omega

#print axioms Resident.prior
#print axioms Resident.keep
#print axioms preserve
#print axioms room

end CVPRelease.RecoverRows
