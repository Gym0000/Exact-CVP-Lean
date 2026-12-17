import ExactCVP.ReleaseScheduleRAMPrice

/-! # Order of an arbitrary complete sequence of physical control returns

A round records the actual header and epilogue endpoints, with an external
visit in between. The connector to the next round is also external. Only
their effects on the caller ABI are used in this module.
-/
namespace CVPRelease.ScheduleRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open FullTile (Locations)
open Split (BlockId schedule)

variable {a b c d T i f B : ℕ} {m u : Memory} {l : Locations} {H : Program}
  {s t y z : State} {g g' : BlockId a b c T}

/-- The external body can change the incumbent and all scratch. The next
control fragment needs just the original arguments and the loop bank. -/
def Carries (m u : Memory) : Prop :=
  ∀ j, (100 ≤ j ∧ j ≤ 104 ∨ 108 ≤ j ∧ j ≤ 111 ∨
    130 ≤ j ∧ j ≤ 137 ∨ 150 ≤ j ∧ j ≤ 156) → u j = m j

theorem Parked.carries (p : Parked m u) : Carries m u := fun j hj => p j (by omega)

theorem Carries.cursor (p : Carries m u) (x : Cursor l a b c d T i m) :
    Cursor l a b c d T i u :=
  ⟨x.input.keep (fun j hj => p j (by omega)),x.saved.keep (fun j lo hi => p j (by omega)),
    x.cur.keep (fun j lo hi => p j (by omega))⟩

theorem BlockAt.unique (x : BlockAt g m) (y : BlockAt g' m) : g = g' := by
  have a1 := x.gx.symm.trans y.gx
  have b1 := x.gy.symm.trans y.gy
  have c1 := x.gz.symm.trans y.gz
  exact Prod.ext (Fin.ext (Int.ofNat_inj.mp a1))
    (Prod.ext (Fin.ext (Int.ofNat_inj.mp b1)) (Fin.ext (Int.ofNat_inj.mp c1)))

/-- Recover the semantic postcondition of any certified physical return. -/
theorem Return.visit (r : Return H headerOps B 8 headerWrites s t)
    (h : Positive a b c T) (x : Active a b c T i s.mem) :
    Visit i (unrank i (h.inRange x.lt)) t.mem := by
  obtain ⟨_,path,out⟩ := header_checked h x le_rfl
  rw [← r.checked.out,path.out]
  exact out

theorem Return.advanced (r : Return H epilogueOps B 5 epilogueWrites s t)
    (h : Positive a b c T) (x : Active a b c T i s.mem) (free : s.mem 220 = (f : ℤ)) :
    Advanced a b c T i f s.mem t.mem := by
  obtain ⟨_,path,out⟩ := epilogue_checked h x free le_rfl
  rw [← r.checked.out,path.out]
  exact out

/-- The four breakpoints surround two charged fragments. -/
structure Round (a b c T : ℕ) where
  start : State
  selected : State
  returned : State
  stop : State
  id : BlockId a b c T
  frontier : ℕ

namespace Round

variable {r : Round a b c T}

/-- There is no schedule index, order, expected number of calls, or assumed
arithmetic postcondition in this trace condition. The ID is read from the
six output words and the frontier from the physical return word. -/
structure Valid (H : Program) (r : Round a b c T) : Prop where
  test : 0 < r.start.mem 150
  enter : Return H headerOps (indexWidth a b c) 8 headerWrites r.start r.selected
  read : BlockAt r.id r.selected.mem
  body : Carries r.selected.mem r.returned.mem
  free : r.returned.mem 220 = (r.frontier : ℤ)
  leave : Return H epilogueOps (epilogueWidth a b c r.frontier) 5 epilogueWrites
    r.returned r.stop

/-- Record a pair of placed calls around an externally supplied return.
The incoming incumbent of the epilogue is wholly arbitrary. -/
theorem record (h : Positive a b c T) (x : Active a b c T i s.mem)
    (enter : Return H headerOps (indexWidth a b c) 8 headerWrites s y)
    (body : Carries y.mem z.mem) (free : z.mem 220 = (f : ℤ))
    (leave : Return H epilogueOps (epilogueWidth a b c f) 5 epilogueWrites z t) :
    Valid H (Round.mk s y z t (unrank i (h.inRange x.lt)) f) :=
  ⟨x.pos,enter,(enter.visit h x).block,body,free,leave⟩

/-- Both externally supplied gaps are independent of the arithmetic proof. -/
theorem Valid.progress (v : Valid H r) (h : Positive a b c T)
    (x : Cursor l a b c d T i r.start.mem) :
    Visit i r.id r.selected.mem ∧ FullTile.Descriptors l d r.id r.selected.mem ∧
    Advanced a b c T i r.frontier r.returned.mem r.stop.mem ∧
    Cursor {l with pad := r.frontier} a b c d T (i+1) r.stop.mem := by
  have active : Active a b c T i r.start.mem := ⟨x.cur,v.test⟩
  have out := v.enter.visit h active
  have eq := out.block.unique v.read
  have selected := x.after_header v.enter.frame
  have back := v.body.cursor selected
  have act := out.active.keep (u := r.returned.mem) (fun j lo hi => v.body j (by omega))
  have adv := v.leave.advanced h act v.free
  rw [eq] at out
  exact ⟨out,out.descriptors selected.input,adv,adv.cursor back⟩

/-- Actual PC displacements of the straight-line fragments. -/
def ticks (r : Round a b c T) :=
  (r.selected.pc - r.start.pc) + (r.stop.pc - r.returned.pc)

/-- The body's time is excluded at its two real breakpoints. -/
def elapsed (r : Round a b c T) :=
  (r.selected.time - r.start.time) + (r.stop.time - r.returned.time)

theorem Valid.ticks (v : Valid H r) : r.ticks = 13 := by
  rw [Round.ticks,v.enter.next,v.leave.next,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]

theorem Valid.clock (v : Valid H r) :
    r.elapsed = Clear.blockCharge headerOps r.start.mem +
      Clear.blockCharge epilogueOps r.returned.mem := by
  rw [elapsed,v.enter.clock,v.leave.clock,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]

theorem Valid.paid (v : Valid H r) (hb : indexWidth a b c ≤ B)
    (hf : epilogueWidth a b c r.frontier ≤ B) :
    r.elapsed ≤ (28 + (B+12)^2)*13 := by
  have p : r.selected.time - r.start.time ≤ (28 + (B+12)^2)*8 :=
    v.enter.elapsed.bound.2.trans (budget_mono hb).2
  have q : r.stop.time - r.returned.time ≤ (28 + (B+12)^2)*5 :=
    v.leave.elapsed.bound.2.trans (budget_mono hf).2
  unfold elapsed
  omega

end Round

/-- A complete sequence from an arbitrary pointer to the zero test.
No PC relation is imposed between fragments across either external gap. -/
inductive Chain (H : Program) : State → List (Round a b c T) → State → Prop
  | done {s : State} (zero : s.mem 150 = 0) : Chain H s [] s
  | step {r : Round a b c T} {next : State} {rs : List (Round a b c T)} {t : State}
      (round : Round.Valid H r) (link : Carries r.stop.mem next.mem)
      (tail : Chain H next rs t) : Chain H r.start (r :: rs) t

variable {rs : List (Round a b c T)}

theorem Chain.suffix (tr : Chain H s rs t) (h : Positive a b c T)
    (cur : Cursor l a b c d T i s.mem) :
    rs.map Round.id = (schedule a b c T).drop i ∧
    t.mem 150 = 0 ∧ t.mem 151 = (count a b c T : ℤ) ∧
    ∃ p, Cursor {l with pad := p} a b c d T (count a b c T) t.mem := by
  induction tr generalizing l i with
  | done zero =>
    have endIndex := cur.cur.done_iff.mp zero
    subst i
    exact ⟨by rw [count_eq,List.drop_length]; rfl,zero,cur.cur.next,l.pad,cur⟩
  | @step r next rest t ok link _ ih =>
    obtain ⟨visit,_,_,out⟩ := ok.progress h cur
    obtain ⟨order,zero,last,p,finish⟩ := ih (link.cursor out)
    have actual := visit.rest.suffix_eq
    rw [visit.active.cur.next,Int.toNat_natCast] at actual
    exact ⟨by rw [List.map_cons,order,actual],zero,last,p,finish⟩

/-- Every recorded header meets the counter invariant and presents the
six words and all original descriptors to the body at the same time. -/
theorem Chain.each (tr : Chain H s rs t) (h : Positive a b c T)
    (cur : Cursor l a b c d T i s.mem) :
    ∀ r ∈ rs, 0 < r.selected.mem 150 ∧
      r.selected.mem 150 + r.selected.mem 151 = (count a b c T : ℤ) ∧
      r.selected.mem 151 = (rank r.id : ℤ) ∧
      (∃ p, FullTile.Descriptors {l with pad := p} d r.id r.selected.mem) ∧
      r.stop.mem 111 = r.returned.mem 220 ∧
      r.stop.mem 151 = r.returned.mem 151 + 1 ∧ r.stop.mem 150 = r.returned.mem 150 - 1 := by
  induction tr generalizing l i with
  | done => simp
  | step ok link _ ih =>
    obtain ⟨visit,desc,e,out⟩ := ok.progress h cur
    intro r hr
    rcases List.mem_cons.mp hr with rfl | mem
    · exact ⟨visit.active.pos,visit.active.cur.balance,by rw [visit.unique]; exact visit.active.cur.next,
        ⟨l.pad,desc⟩,e.copied,e.inc,e.dec⟩
    · exact ih (link.cursor out) r mem

theorem Chain.ticks (tr : Chain H s rs t) : (rs.map Round.ticks).sum = 13 * rs.length := by
  induction tr with
  | done => simp
  | step ok _ _ ih =>
    rw [List.map_cons,List.sum_cons,ok.ticks,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

#print axioms Round.Valid.progress
#print axioms Round.Valid.clock
#print axioms Chain.suffix
#print axioms Chain.each
#print axioms Chain.ticks

end CVPRelease.ScheduleRAM
