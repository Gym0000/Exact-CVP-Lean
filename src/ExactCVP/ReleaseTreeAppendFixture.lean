import ExactCVP.ReleaseTreeAppendCaller

/-! # Satisfiability over arbitrary dirty memory below the mark limit -/

namespace CVPRelease.TreeAppend

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open CVPRelease.Flow (Segment Exit)
open LeafBatch (Job Row Route)
open FlagImage (Stage)
open CVP.IntegerAveraging (Vec)
open TreeEdge (Args floorAddr)
open AppendRoots (cursor Controller)

variable {d r D c : ℕ} {J : Job d r D c} {a : Args} {P : Program} {s z : State}

open EndLeaf (Request)
open TreeEdge (packed)
variable {xs : List (Vec (15*d+r))} {left : ℕ}

/-- Install only the required old words, keeping the rest of the buffer
arbitrary. This is an existence witness for inputs, outside the program. -/
private theorem fill (old : Memory) (p : ℕ) (ws : List ℤ) :
    ∃ v, WordsAt v p ws ∧ SameOutside (rg p ws.length) old v := by
  induction ws generalizing p with
  | nil => exact ⟨old,wordsAt_nil _ _,SameOutside.refl _ _⟩
  | cons x ws ih =>
    obtain ⟨v,data,fr⟩ := ih (p+1)
    refine ⟨v.update p x,wordsAt_cons.mpr ⟨by simp,?_⟩,?_⟩
    · intro j
      rw [Finsupp.update_apply,ite_eq_right (show p+1+j.val ≠ p by omega)]
      exact data j
    · intro i hi
      rw [mem_rg,List.length_cons] at hi
      rw [Finsupp.update_apply,ite_eq_right (show i ≠ p by omega)]
      exact fr _ (by rw [mem_rg]; omega)

theorem packed_input (q : Request d r D c) (k H Y pc : ℕ) (old : Memory)
    (high : 256 < a.acc) (count : a.prior = xs.length) (rem : a.remaining = left+1)
    (room : cursor a.acc xs + a.B*(15*d+r) ≤ a.mat) :
    let J := packed q a k H Y pc
    ∃ m, TreeEdge.Input J a m ∧ Reserve J a xs left m ∧ Guest.Clean J.stop m ∧
      (∀ i, 256 < i → i < a.acc → m i = old i) ∧
      (∀ i, cursor a.acc xs ≤ i → i < a.mat → m i = old i) ∧
      (∀ i, floorAddr J ≤ i → i < J.stop → m i = old i) := by
  intro J
  have base : a.acc ≤ cursor a.acc xs := Nat.le_add_right ..
  have before := (Nat.le_add_right ..).trans room
  have mat := high.trans_le (base.trans before)
  obtain ⟨layout,g⟩ := TreeEdge.packed_layout q mat k H Y pc
  have lo : a.mat ≤ floorAddr J := (Nat.le_add_right ..).trans g.below
  have le : floorAddr J ≤ J.stop := (TreeEdge.floor_le layout).trans (Nat.le_add_right ..)
  let clean := old.filter (· < J.stop)
  obtain ⟨u,words,fr⟩ := fill clean a.acc (cw xs)
  obtain ⟨m,input,keep⟩ := TreeEdge.packed_input q mat k H Y pc u
  have outside (i : ℕ) (hi : 256 < i) (loc : i < a.mat ∨ floorAddr J ≤ i)
      (off : i < a.acc ∨ cursor a.acc xs ≤ i) : m i = if i < J.stop then old i else 0 := by
    have away : i ∉ rg a.acc (cw xs).length := by
      rw [mem_rg,AppendRoots.cw_size]
      unfold cursor at off
      omega
    exact (keep i hi loc).trans ((fr i away).trans (Finsupp.filter_apply ..))
  refine ⟨m,input,⟨high,count,rem,room.trans lo,?_⟩,?_,?_,?_,?_⟩
  · intro i
    have h : a.acc+i.val < cursor a.acc xs :=
      Nat.add_lt_add_left (i.isLt.trans_eq (AppendRoots.cw_size _)) _
    exact (keep _ (by omega) (.inl (h.trans_le before))).trans (words i)
  · intro i hi
    exact (outside i (by omega) (.inr (by omega)) (.inr (by omega))).trans (ite_eq_right (by omega))
  · intro i hi low
    exact (outside i hi (.inl (by omega)) (.inl low)).trans (ite_eq_left (by omega))
  · intro i hi low
    exact (outside i (by omega) (.inl low) (.inr hi)).trans (ite_eq_left (by omega))
  · intro i hi low
    exact (outside i (by omega) (.inr hi) (.inr (by omega))).trans (ite_eq_left low)

namespace Tests
open LinftySVP.Algorithm (init)
open EndLeaf.Boundary (host host_at)

theorem fixture (q : Request d r D c) (k H Y pc : ℕ) (old : Memory)
    (clock peak : ℕ) (tail : Program) (high : 256 < a.acc) (count : a.prior = xs.length)
    (rem : a.remaining = left+1) (room : cursor a.acc xs + a.B*(15*d+r) ≤ a.mat)
    (b : (packed q a k H Y pc).Valid) :
    let J := packed q a k H Y pc
    ∃ m, TreeEdge.Input J a m ∧ Reserve J a xs left m ∧ Guest.Clean J.stop m ∧
      (∀ i, cursor a.acc xs ≤ i → i < a.mat → m i = old i) ∧
      let s := {init m with pc := pc, time := clock, peak := peak}
      ∃ μ, Execution J a xs left (host pc program tail) s μ ∧
        ∀ x ∈ μ.support, Ret J a xs left s x.value x.state := by
  intro J
  obtain ⟨m,input,res,clean,_,dirty,_⟩ := packed_input q k H Y pc old high count rem room
  have g := (TreeEdge.packed_layout q (high.trans_le
    ((show a.acc ≤ cursor a.acc xs from Nat.le_add_right ..).trans
      ((Nat.le_add_right ..).trans room))) k H Y pc).2
  refine ⟨m,input,res,clean,dirty,?_⟩
  intro s
  obtain ⟨μ,e⟩ := placed (s := s) b g input res rfl rfl (host_at pc program tail)
  exact ⟨μ,e,fun _ hx => (e.path hx).ret b.layout g res clean rfl⟩

end Tests
#print axioms packed_input
#print axioms Tests.fixture
end CVPRelease.TreeAppend
