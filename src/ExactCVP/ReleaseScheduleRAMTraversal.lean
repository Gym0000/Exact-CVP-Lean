import ExactCVP.ReleaseScheduleRAMTrace

/-! # Exact counts and aggregate charged time for sequential visits -/
namespace CVPRelease.ScheduleRAM

open LinftySVP.Algorithm
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open FullTile (Locations)
open Split (BlockId schedule)

variable {a b c d T w i p f B : ℕ} {l : Locations}
  {H : Program} {s v t : State} {rs : List (Round a b c T)}
  {J : Split.IntInput a b c d}

theorem Return.started (r : Return H prologueOps B 24 prologueWrites s v)
    (h : Positive a b c T) (x : Inputs l a b c d T s.mem) :
    Started l a b c d T v.mem := by
  obtain ⟨_,path,out⟩ := prologue_checked h x le_rfl
  rw [← r.checked.out,path.out]
  exact out

/-- A single physical returned bank meets the displacement condition. -/
theorem round_growth {r : Round a b c T} (valid : Round.Valid H r)
    (bw : FullTile.Bounds w J)
    (returned : let W := J.weights r.id
                r.returned.mem 220 =
                  (nextPad (r.start.mem 111).toNat T d (height (encode W.ab W.bc W.ca)) : ℤ)) :
    Grows (r.start.mem 111).toNat r.frontier T d w := by
  have eq := Int.ofNat_inj.mp (valid.free.symm.trans returned)
  rw [eq]
  exact physical_growth bw r.id _

/-- Any common bit ceiling gives a direct upper bound without a hypothesis
on how the external visit computes the frontier. -/
theorem Chain.paid (tr : Chain H s rs t) (hb : indexWidth a b c ≤ B)
    (hf : ∀ r ∈ rs, epilogueWidth a b c r.frontier ≤ B) :
    (rs.map Round.elapsed).sum ≤ (28 + (B+12)^2) * (13*rs.length) := by
  induction tr with
  | done => simp
  | step ok _ _ ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.mul_add,Nat.add_comm
      ((28 + (B+12)^2) * (13 * _))]
    exact Nat.add_le_add (ok.paid hb (hf _ List.mem_cons_self))
      (ih (fun r hr => hf r (List.mem_cons_of_mem _ hr)))

/-- For the physical solver the common bit ceiling is obtained by induction
from the first pad. A bound on each subsequent absolute address is unnecessary. -/
theorem Chain.frontiers (tr : Chain H s rs t) (h : Positive a b c T)
    (cur : Current a b c T i s.mem)
    (start : (s.mem 111).toNat ≤ reach p i T d w)
    (growth : ∀ r ∈ rs, Grows (r.start.mem 111).toNat r.frontier T d w) :
    (t.mem 111).toNat ≤ reach p (count a b c T) T d w ∧
    ∀ r ∈ rs, r.frontier ≤ reach p (count a b c T) T d w := by
  induction tr generalizing i with
  | done zero =>
    rw [cur.done_iff.mp zero] at start
    exact ⟨start,by simp⟩
  | @step r next rest t ok link _ ih =>
    have act : Active a b c T i r.start.mem := ⟨cur,ok.test⟩
    have selected := ok.enter.visit h act
    have back := selected.active.keep (u := r.returned.mem) (fun j lo hi => ok.body j (by omega))
    have out := ok.leave.advanced h back ok.free
    have fx := (growth r List.mem_cons_self).step start
    have nextPos := out.cur.keep (u := next.mem) (fun j lo hi => link j (by omega))
    have bound : (next.mem 111).toNat ≤ reach p (i+1) T d w := by
      rw [link 111 (by decide),out.frontier,Int.toNat_natCast]
      exact fx
    obtain ⟨last,tail⟩ := ih nextPos bound (fun u hu => growth u (List.mem_cons_of_mem _ hu))
    refine ⟨last,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | mem
    · exact fx.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ act.lt) _)
    · exact tail _ mem

/-- Full traversal from the physical initialization. The supplied chain
records the external boundaries. It contains no assumed schedule order. -/
theorem traversal (h : Positive a b c T) (x : Inputs l a b c d T s.mem)
    (init : Return H prologueOps (prologueWidth l a b c d T) 24 prologueWrites s v)
    (tr : Chain H v rs t) :
    rs.map Round.id = schedule a b c T ∧ (rs.map Round.id).Nodup ∧
    (∀ g : BlockId a b c T, g ∈ rs.map Round.id) ∧
    rs.length = count a b c T ∧
    v.pc - s.pc + (rs.map Round.ticks).sum = 24 + 13*count a b c T ∧
    t.mem 150 = 0 ∧ t.mem 151 = (count a b c T : ℤ) ∧
    ∃ p, Cursor {l with pad := p} a b c d T (count a b c T) t.mem := by
  have cur := (init.started h x).cursor
  obtain ⟨ord,last⟩ := tr.suffix h cur
  rw [List.drop_zero] at ord
  have len : rs.length = count a b c T := by rw [count_eq,← ord,List.length_map]
  refine ⟨ord,ord.symm ▸ Split.schedule_nodup ..,?_,len,?_,last⟩
  · rw [ord]
    exact Split.mem_schedule
  · rw [init.next,Nat.add_sub_cancel_left,tr.ticks,len]

/-- A sum over actual clock differences. This excludes time charged by
the body and by any external tests, jumps or other connectors. -/
theorem traversal_paid (h : Positive a b c T) (x : Inputs l a b c d T s.mem)
    (init : Return H prologueOps (prologueWidth l a b c d T) 24 prologueWrites s v)
    (tr : Chain H v rs t)
    (growth : ∀ r ∈ rs, Grows (r.start.mem 111).toNat r.frontier T d w) :
    let cap := totalBudget l a b c d T w
    v.pc - s.pc + (rs.map Round.ticks).sum = cap.ticks ∧
    v.time - s.time + (rs.map Round.elapsed).sum ≤ cap.time ∧
    (t.mem 111).toNat ≤ reach l.pad (count a b c T) T d w ∧
    (t.mem 111).toNat.size ≤ uniformWidth l a b c d T w := by
  intro cap
  have start := init.started h x
  have atZero : (v.mem 111).toNat ≤ reach l.pad 0 T d w := by
    rw [start.input.pad,Int.toNat_natCast,reach,Nat.zero_mul,Nat.add_zero]
  obtain ⟨last,each⟩ := tr.frontiers h start.active.cur atZero growth
  obtain ⟨_,_,_,len,ticks,_⟩ := traversal h x init tr
  have ip : v.time-s.time ≤ (28 + (uniformWidth l a b c d T w+12)^2)*24 :=
    init.elapsed.bound.2.trans (budget_mono (prologue_fits l a b c d T w)).2
  have cost := tr.paid (header_fits l a b c d T w)
    (fun r hr => epilogue_fits h le_rfl (each r hr))
  rw [len] at cost
  refine ⟨ticks,?_,last,?_⟩
  · change _ ≤ (28 + (uniformWidth l a b c d T w+12)^2)*(24+13*count a b c T)
    rw [Nat.mul_add]
    exact Nat.add_le_add ip cost
  · have size := epilogue_fits (l := l) h le_rfl last
    rw [epilogueWidth_eq] at size
    omega

#print axioms round_growth
#print axioms Chain.paid
#print axioms Chain.frontiers
#print axioms traversal
#print axioms traversal_paid

end CVPRelease.ScheduleRAM
