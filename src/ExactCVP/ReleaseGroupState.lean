import ExactCVP.ReleaseGroupEngine

/-! # Persistent state for a chronological dense traversal

Only a fixed bank and actual high arrays survive. Address 257 is the
caller anchor. It is distinct from the disposable guest header 258–264.
The cursor bound is additive in the number of completed visits.
-/
namespace CVPRelease.GroupState
open LinftySVP.Algorithm (Program State Memory WellFormed)
open CVPRelease.GroupGate (Data Outcome Layout)
open GroupEngine (Budget Output OutputRow)
open Spec (Basis Coeff)
open TileRows (chosen hashPairs)

variable {m n : ℕ}

def order (D : Data m n) (a : D.Draw) := chosen (hashPairs a D.xs)

structure Room (D : Data m n) (b : Budget) (step : ℕ) : Prop where
  high : 265 ≤ D.p
  failure : GroupAbort.stop D ≤ D.p+b.growth
  good : ∀ a, D.Pass a → (D.plan a).next + D.Q*step ≤ D.p+b.growth

/-- The address of each chosen key is found in the original descriptor
table. No chronological coefficient list is an extra machine input. -/
structure Store (D : Data m n) (a : D.Draw) (P : Program) (s : State)
    (A : Basis m n) (t : Fin m → ℚ) (b : Budget) (step : ℕ)
    (ds : List (Coeff n)) (credit : ℕ) (x : Option (Coeff n))
    (u : Memory) (j f : ℕ) : Prop where
  accepted : D.Pass a
  offset : j + ds.length = D.groups a
  suffix : ds = (order D a).drop j
  small : credit ≤ D.Q
  bank : GroupBoot.Bank D a j f credit ds.length u
  target : u 182 = s.mem 182
  result : OutputRow n b.width f u x
  owned : u 183 = 1 → D.p ≤ (u 184).toNat
  score : ∀ y, x = some y → u 185 = CVPBase.Distance.key A t y
  low : (D.plan a).next ≤ f
  cap : f ≤ (D.plan a).next+j*step
  clean : Guest.Clean f u
  source : ∃ v k, Outcome D P s a v k ∧ ∀ i,
    i = 257 ∨ (265 ≤ i ∧ i < (D.plan a).next) → u i = v.mem i

def AtPC (D : Data m n) (a : D.Draw) (P : Program) (s : State)
    (A : Basis m n) (t : Fin m → ℚ) (b : Budget) (step pc : ℕ) : OnlineLimit.Cursor n :=
  fun ds credit x z => z.pc = pc ∧ z.halted = false ∧ WellFormed z ∧
    ∃ j f, Store D a P s A t b step ds credit x z.mem j f

def Result (D : Data m n) (s : State) (pc : ℕ) (b : Budget) (x : Option (Coeff n)) (z : State) :=
  Output D s pc b x z ∧ z.mem 257 = s.mem 257 ∧
    (z.mem 183 = 1 → D.p ≤ (z.mem 184).toNat)

variable {D : Data m n} {a : D.Draw} {P : Program} {s z : State} {A : Basis m n}
    {t : Fin m → ℚ} {b : Budget} {ds : List (Coeff n)} {x : Option (Coeff n)}
    {step j f c pc : ℕ} {u : Memory}

theorem order_length (ha : D.Pass a) : (order D a).length = D.groups a := by
  unfold order Data.groups GroupBuild.groups
  rw [D.raw a ha]

theorem count (ha : D.Pass a) : D.groups a ≤ D.Q :=
  (GroupBuild.groups_le ..).trans ((D.size a ha).le.trans (D.fits a ha))

theorem before (ha : D.Pass a) : D.p ≤ (D.plan a).next := by
  have h := GroupGate.after_ids D a
  rw [Data.next,ite_eq_left ha] at h
  exact D.past.le.trans ((Nat.le_add_right ..).trans h)

theorem init (e : GroupEntry.Entry D P s a z) (l : Layout D) (clean : Guest.Clean D.p s.mem)
    (well : WellFormed z) (A : Basis m n) (t : Fin m → ℚ) (b : Budget) (step : ℕ) :
    AtPC D a P s A t b step (s.pc+806) (order D a) (D.Q-D.total a) none z := by
  have length := order_length e.ok
  obtain ⟨v,k,o,h⟩ := e.history
  refine ⟨e.pc,e.live,well,0,(D.plan a).next,e.ok,by rw [Nat.zero_add,length],
    List.drop_zero.symm,Nat.sub_le ..,?_,e.target,⟨e.start.flag,e.start.row,e.start.score⟩,
    (by rw [e.start.flag];simp),(fun _ eq => nomatch eq),le_rfl, Nat.le_add_right ..,e.clean l clean,v,k,o,?_⟩
  · rw [length];exact e.start.bank
  · exact fun i hi => h i (by omega)

namespace Store

variable (h : Store D a P s A t b step ds c x u j f)
include h

theorem index : j ≤ D.Q :=
  ((Nat.le_add_right ..).trans h.offset.le).trans (count h.accepted)

theorem left : ds.length ≤ D.Q :=
  ((Nat.le_add_left ..).trans h.offset.le).trans (count h.accepted)

theorem free : D.p ≤ f := (before h.accepted).trans h.low

theorem end_le (r : Room D b step) : f ≤ D.p+b.growth :=
  h.cap.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right step h.index) _).trans
    (r.good a h.accepted))

theorem older (i : ℕ) (hi : 265 ≤ i) (prior : i < D.p) : u i = s.mem i := by
  obtain ⟨v,k,o,frame⟩ := h.source
  exact (frame _ (.inr ⟨hi,prior.trans_le (before h.accepted)⟩)).trans
    (o.frame.high _ (by omega) (.inl prior))

theorem anchor (r : Room D b step) : u 257 = s.mem 257 := by
  obtain ⟨v,k,o,frame⟩ := h.source
  have := r.high
  exact (frame _ (.inl rfl)).trans (o.frame.high _ (by decide) (.inl (by omega)))

theorem done (r : Room D b step) (dest : z.pc = pc) (live : z.halted = false) (mem : z.mem = u) :
    Result D s pc b x z := by
  subst u
  exact ⟨⟨dest,live,h.older,f,h.bank.free,h.free,h.end_le r,h.clean,h.result⟩,h.anchor r,h.owned⟩

end Store

theorem first_miss (e : GroupEntry.Miss D P s pc a z) (r : Room D b step)
    (input : GroupGate.Input D s.mem) (fresh : Guest.Clean D.p s.mem) :
    Result D s pc b none z := by
  have := r.high
  refine ⟨GroupEngine.miss input fresh r.failure e,e.high 257 (by decide) (.inl (by omega)),?_⟩
  obtain ⟨_,_,_,clear⟩ := e.history
  rw [clear.miss];simp

#print axioms init
#print axioms Store.done
#print axioms first_miss
end CVPRelease.GroupState
