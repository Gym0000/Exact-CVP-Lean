import ExactCVP.ReleaseFlagPrice

/-!
# Local physical obligations around the actual projected SVP site

The initial and updated banks describe integer columns, targets, the
accumulated change and the free tail. Projection and reduction are
deterministic tasks. The latter receives a pointer to a stored winner,
including on a miss. Neither task is asked for a distribution of replies.
-/
namespace CVPRelease.FlagImage
open LinftySVP.Algorithm (Program State Memory WellFormed run)
open CVP.Parameters (Schedule Cost)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay record query)
open FlagLayout (Bases Data)
open GramRebase (current projected cacheWidth)

structure Budget where
  boot : Cost
  reserve : Cost
  pre : Cost
  post : Cost

structure Budget.Small (b : Budget) : Prop where
  boot : CVP.Parameters.HasRate b.boot 0
  reserve : CVP.Parameters.HasRate b.reserve 0
  pre : CVP.Parameters.HasRate b.pre 0
  post : CVP.Parameters.HasRate b.post 0

/-- Reserve separate space for the query and postprocessing parts of a turn.
The guest may use a much larger temporary bank and must leave it clean. -/
def Budget.grow (b : Budget) : Cost := fun n L => b.reserve n L + b.reserve n L

theorem Budget.Small.grow {b : Budget} (h : b.Small) : CVP.Parameters.HasRate b.grow 0 :=
  h.reserve.add h.reserve

structure Slots where
  bank : ℕ
  wire : ℕ
  raw : ℕ
  decode : ℕ
  matrix : ℕ
  target : ℕ
  rows : ℕ
  scores : ℕ

structure Local (H : Program) (s t : State) (B : ℕ) : Prop where
  run : ∃ k ≤ B, LinftySVP.Algorithm.run H k s = PMF.pure t
  time : t.time ≤ s.time+B
  live : t.halted = false

structure Keep (a : Bases) (s t : State) : Prop where
  bank : ∀ j, 240 ≤ j → j < 256 → t.mem j = s.mem j
  prior : ∀ j, 258 ≤ j → j < a.free → t.mem j = s.mem j

variable {m n : ℕ}

def resident (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (i : ℕ) (a : Bases) (s : State) :=
  Data c A t a (current A t x i) (replay A x i).change i s.mem

def instanceRows (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n) (i : Fin n) :=
  projected (current A t x i.val) (GramScale.rhs A t) i.val

def scale (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n) (i : Fin n) :=
  GramRebase.scale (current A t x i.val) (GramScale.rhs A t) (Twice.inputDen A t) i.val

structure Cursor (p : Fragments) (S : Program) (c : Schedule) (b : Budget)
    (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n) (i : ℕ) (s : State) : Prop where
  live : s.halted = false
  well : WellFormed s
  pc : s.pc = site p S n i
  stored : ∃ a, resident c A t x i a s ∧ a.free ≤ reached b.grow n (cvpBits A t).length i

structure Launch (p : Fragments) (b : Budget) (A : Basis m n) (t : Fin m → ℚ)
    (x : Tapes n) (i : Fin n) (a : Bases) (s u : State) (l : Slots) : Prop where
  pc : u.pc = batchPC p
  kept : Keep a s u
  low : a.free ≤ l.scores
  high : l.bank ≤ a.free + b.reserve n (cvpBits A t).length
  vec : u.mem 51 = (l.bank:ℤ)
  mat : u.mem 52 = ((l.bank + (n-i.val):ℕ):ℤ)
  ready : BatchPick.Start l.bank l.wire l.raw l.decode l.matrix l.target l.rows l.scores
    (cacheWidth (cvpBits A t).length) (Driver.rounds n) (instanceRows A t x i) (query A x i) u

/-- This contract names only memory and its physical meaning. It is
independent of the selector implementation and its internal label type. -/
structure Picked (p : Fragments) (S : Program) (b : Budget) (A : Basis m n)
    (t : Fin m → ℚ) (x : Tapes n) (i : Fin n) (a : Bases) (s z : State)
    (batch : SVPBoost.Tape (n-i.val)) : Prop where
  pc : z.pc = updatePC p S
  live : z.halted = false
  well : WellFormed z
  kept : Keep a s z
  chosen : ∃ F src : ℕ, a.free ≤ F ∧ F ≤ a.free+b.reserve n (cvpBits A t).length ∧
    258 ≤ src ∧ src + (n-i.val) ≤ F ∧ Guest.Clean F z.mem ∧
    z.mem 50 = ((n-i.val:ℕ):ℤ) ∧ z.mem 51 = (F:ℤ) ∧
    z.mem 52 = ((F+(n-i.val):ℕ):ℤ) ∧ z.mem 53 = (src:ℤ) ∧
    Edge.RowAt z.mem src (Greedy.winner A (record x i batch) i)

/-- The two deterministic intervals surrounding the concrete SVP batch. -/
structure Kernel (p : Fragments) (H S : Program) (c : Schedule) (b : Budget)
    (A : Basis m n) (t : Fin m → ℚ) : Prop where
  project : ∀ (x : Tapes n) (i : Fin n) a s,
    resident c A t x i.val a s → a.free ≤ reached b.grow n (cvpBits A t).length i.val →
    s.halted = false → WellFormed s → s.pc = headPC p →
    Guest.Placed H (headPC p) (p.project (headPC p)) →
    ∃ u l, Local H s u (b.pre n (cvpBits A t).length) ∧ Launch p b A t x i a s u l
  update : ∀ (x : Tapes n) (i : Fin n) a s z batch,
    resident c A t x i.val a s → a.free ≤ reached b.grow n (cvpBits A t).length i.val →
    Picked p S b A t x i a s z batch →
    Guest.Placed H (updatePC p S) (p.update (updatePC p S)) →
    ∃ u r, Local H z u (b.post n (cvpBits A t).length) ∧ u.pc = repeatPC p S ∧
      resident c A t (record x i batch) (i.val+1) r u ∧
      r.free ≤ a.free+b.grow n (cvpBits A t).length

/-- Bootstrap plus the two local intervals. -/
structure Tasks (p : Fragments) (H S : Program) (c : Schedule) (b : Budget)
    (A : Basis m n) (t : Fin m → ℚ) : Prop extends Kernel p H S c b A t where
  setup : ∀ s, ColumnGate.Ready c A t s → Guest.Placed H 261 (p.setup 261) →
    ∃ u, Local H s u (b.boot n (cvpBits A t).length) ∧ u.pc = guardPC p ∧
      FlagLayout.Initial c A t u.mem

variable {p : Fragments} {H S : Program} {b : Budget} {A : Basis m n} {t : Fin m → ℚ}
    {s u : State} {l : Slots} {a : Bases} {i : Fin n} {x : Tapes n}

theorem Local.well {B : ℕ} (h : Local H s u B) (hs : WellFormed s) : WellFormed u := by
  obtain ⟨_,_,run⟩ := h.run
  exact Verdict.run_wellFormed H _ hs (by rw [run]; simp)

theorem Launch.high_le (h : Launch p b A t x i a s u l)
    (le : a.free ≤ reached b.grow n (cvpBits A t).length i.val) :
    l.bank ≤ top b.grow n (cvpBits A t).length := by
  have last : (i.val+1)*b.grow n (cvpBits A t).length ≤
      (n+1)*b.grow n (cvpBits A t).length := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at last
  unfold top reached at *
  have rem : b.reserve n (cvpBits A t).length ≤ b.grow n (cvpBits A t).length :=
    Nat.le_add_right ..
  exact h.high.trans (by omega)

theorem Launch.next (h : Launch p b A t x i a s u l) {T : ℕ} {ν}
    (calls : BatchPick.Complete H S l.bank l.wire l.matrix l.target l.rows l.scores
      (cacheWidth (cvpBits A t).length) (Driver.rounds n) T u (instanceRows A t x i)
      (query A x i) (scale A t x i:ℚ) h.ready.call.pos ν)
    {z} (hz : z ∈ ν.support) : Picked p S b A t x i a s z.state z.value := by
  obtain ⟨out,pc,live,wf,clean,vec,mat,prior,_,_,bank⟩ := calls.valid z hz
  have below : l.scores + (n-i.val+Driver.rounds n) ≤ l.bank := h.ready.lay.outEnd
  have limit : l.rows + (n-i.val+Driver.rounds n)*(n-i.val) ≤ l.bank := h.ready.lay.zEnd
  have high := h.ready.lay.zHigh
  have start := h.low
  have small := out.address.2.2.1
  have len : z.value.length = Driver.rounds n := by
    apply (SVPBoost.tapes_support (S:=S) (Q:=query A x i) (T:=T) _).mp _ |>.1
    rw [← calls.law]
    exact (PMF.mem_support_map_iff ..).mpr ⟨_,hz,rfl⟩
  rw [len] at small
  have fit := out.address.2.1
  refine ⟨by rw [pc,h.pc]; rfl,live,wf,⟨fun j lo hi => (bank j lo hi).trans (h.kept.bank j lo hi),
    fun j lo hi => (prior j lo (by omega)).trans (h.kept.prior j lo hi)⟩,
    l.bank,(z.state.mem 53).toNat,by omega,h.high,by omega,small.trans limit,clean,
    out.rank,vec.trans h.vec,mat.trans h.mat,?_,?_⟩
  · rw [out.ptr,Int.toNat_natCast]
  · have e : Greedy.winner A (record x i z.value) i =
        SVPBoost.select (query A x i) h.ready.call.pos Greedy.tie z.value := by
      rw [Greedy.winner,Greedy.replay_record _ _ _ _ le_rfl,record,Function.update_self]
      rfl
    rw [e,← out.read]
    exact fun _ => rfl

end CVPRelease.FlagImage
