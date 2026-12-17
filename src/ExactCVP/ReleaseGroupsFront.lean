import ExactCVP.ReleaseGroupsWrite

/-! A mathematical invariant for a stream, with the final run kept open.
There is no precomputed list of run boundaries. A new boundary follows
from the key just fetched and the register holding the last observed key. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.Groups

variable {w : Window} {u src dst out k n a c j : ℕ} {f : Fin u → ℕ}
variable {m v : Memory} {ys xs : List (Fin u)} {ds : List Desc} {d : Desc}

/-- `ds` is closed at offset `a`. The open run covers the remaining offsets
up to, but excluding, `k`. -/
structure Segment (f : Fin u → ℕ) (ys : List (Fin u)) (k a c : ℕ) (ds : List Desc) : Prop where
  closed : Partition f ys a ds
  positive : a < k
  bound : k ≤ ys.length
  lower : ∀ d ∈ ds, d.key < c
  same : ∀ j (hj : j < ys.length), a ≤ j → j < k → f ys[j] = c

theorem Segment.finish (s : Segment f ys k a c ds) :
    Partition f ys k (ds ++ [⟨c,a,k-a⟩]) :=
  s.closed.push s.positive s.bound s.lower s.same

theorem Segment.beginRun (h : Partition f ys k ds) (hk : k < ys.length)
    (lt : ∀ d ∈ ds, d.key < f ys[k]) : Segment f ys (k+1) k (f ys[k]) ds := by
  refine ⟨h, by omega, hk, lt, ?_⟩
  intro i _ hi hi'
  have eq : i = k := by omega
  subst i
  rfl

theorem Segment.last_le (s : Segment f ys k a c ds)
    (sorted : ys.Pairwise (fun i j => f i ≤ f j)) (hk : k < ys.length) :
    c ≤ f ys[k] := by
  have ha := s.positive
  have lt := ha.trans hk
  rw [← s.same a lt le_rfl ha]
  exact List.pairwise_iff_getElem.mp sorted a k lt hk ha

theorem Segment.extend (s : Segment f ys k a c ds) (hk : k < ys.length)
    (eq : c = f ys[k]) : Segment f ys (k+1) a (f ys[k]) ds := by
  refine ⟨s.closed, s.positive.trans (Nat.lt_succ_self _), hk, ?_, ?_⟩
  · intro d hd
    exact (s.lower d hd).trans_eq eq
  · intro i hi lo hi'
    by_cases h : i = k
    · subst i; rfl
    · exact (s.same i hi lo (by omega)).trans eq

/-- Register 22 counts all descriptors, including the current one. In the
empty case no premise is imposed on register 28 or the output area. -/
inductive Front (out : ℕ) (f : Fin u → ℕ) (ys : List (Fin u)) : ℕ → ℕ → Memory → Prop
  | empty {s : Memory} (count : s 22 = 0) (prev : s 26 = 0) (seen : s 30 = 0) :
      Front out f ys 0 0 s
  | active {k a c : ℕ} {ds : List Desc} {s : Memory} (seg : Segment f ys k a c ds)
      (table : Table s out (ds ++ [⟨c,a,k-a⟩]))
      (count : s 22 = ((ds.length+1 : ℕ) : ℤ))
      (last : LastRecord (out+3*ds.length) ⟨c,a,k-a⟩ s) :
      Front out f ys k (ds.length+1) s

/-- On empty input all other work registers are protected by the frame. -/
def Scratch (out : ℕ) (ds : List Desc) (m : Memory) : Prop :=
  match ds.getLast? with
  | none => m 26 = 0 ∧ m 30 = 0
  | some d => LastRecord (out+3*(ds.length-1)) d m

theorem Front.finish (h : Front out f ys k n m) :
    ∃ ds, ds.length = n ∧ Partition f ys k ds ∧ Table m out ds ∧ m 22 = (n : ℤ) ∧
      Scratch out ds m := by
  cases h with
  | empty count prev seen => exact ⟨[], rfl, .empty _ _, by simp [Table], count, prev, seen⟩
  | active seg table count last =>
    exact ⟨_, by simp, seg.finish, table, count, by simpa [Scratch] using last⟩

theorem Front.move (h : Front out f ys k n m) (high : 256 < out)
    (fr : SameOutside Radix.motion m v) : Front out f ys k n v := by
  have eq (i : ℕ) (hi : i = 22 ∨ i = 26 ∨ i = 28 ∨ i = 30) : v i = m i :=
    fr _ (by
      simp only [Radix.motion, Finset.mem_insert, Finset.mem_singleton, show ctl = 256 from rfl]
      omega)
  cases h with
  | empty count prev seen =>
    exact .empty ((eq _ (by decide)).trans count) ((eq _ (by decide)).trans prev)
      ((eq _ (by decide)).trans seen)
  | active seg table count last =>
    exact .active seg (table.keep high (fr.mono motion_sub)) ((eq _ (by decide)).trans count)
      (last.move fr)

/-- The selected descriptor either reuses the last slot or starts at the
next free slot. The number `g` is the actual guard value. -/
structure Decision (m : Memory) (out k n a c p e g : ℕ) (ds : List Desc) : Prop where
  table : Table m out ds
  count : m 22 = (n : ℤ)
  prev : m 26 = (p : ℤ)
  seen : m 30 = (e : ℤ)
  gap : Gap p e c g
  choice : (g = 0 ∧ n = ds.length+1 ∧ m 28 = (a : ℤ)) ∨
    (0 < g ∧ n = ds.length ∧ a = k)

theorem Front.decideRow (h : Front out f ys k n m)
    (sorted : ys.Pairwise (fun i j => f i ≤ f j)) (hk : k < ys.length) :
    ∃ ds a p e g, Segment f ys (k+1) a (f ys[k]) ds ∧
      Decision m out k n a (f ys[k]) p e g ds := by
  cases h with
  | empty count prev seen =>
    exact ⟨[], 0, 0, 0, 1, Segment.beginRun (.empty _ _) hk (by simp), by simp [Table],
      count, prev, seen, Or.inl ⟨rfl,rfl,rfl⟩, Or.inr ⟨by decide, rfl, rfl⟩⟩
  | @active k a c ds s seg table count last =>
    have le := seg.last_le sorted hk
    have gap : Gap c 1 (f ys[k]) (f ys[k]-c) := Or.inr ⟨le,rfl,rfl⟩
    rcases le.eq_or_lt with eq | lt
    · exact ⟨ds, a, c, 1, _, seg.extend hk eq, table.init, count, last.key, last.seen, gap,
        Or.inl ⟨by omega, rfl, last.start⟩⟩
    · have lower : ∀ d ∈ ds ++ [⟨c,a,k-a⟩], d.key < f ys[k] := by
        intro d hd
        rcases List.mem_append.mp hd with old | last
        · exact (seg.lower d old).trans lt
        · obtain rfl := List.mem_singleton.mp last
          exact lt
      exact ⟨_, k, c, 1, _, Segment.beginRun seg.finish hk lower, table, count, last.key, last.seen,
        gap, Or.inr ⟨by omega, by simp, rfl⟩⟩

structure StateAt (src dst out : ℕ) (f : Fin u → ℕ) (ys : List (Fin u))
    (k j n : ℕ) (m : Memory) : Prop where
  data : Input m src dst out f ys
  pos : Position k j m
  front : Front out f ys k n m

theorem StateAt.ctrl (s : StateAt src dst out f ys k j n m)
    (lay : Layout w src dst out f) (len : ys.length = u) :
    StateAt src dst out f ys k j n (m.update ctl 1) := by
  have fr := (SameOutside.refl Radix.motion m).update
    (show ctl ∈ Radix.motion by simp [Radix.motion]) (1 : ℤ)
  refine ⟨s.data.frame lay len (fr.mono (motion_sub.trans regs_sub)), ?_,
    s.front.move lay.tableHigh fr⟩
  obtain ⟨idx,rem,unit⟩ := s.pos
  constructor <;> simp [Finsupp.update_apply, show ctl = 256 from rfl, idx, rem, unit]

end CVPRelease.Groups
