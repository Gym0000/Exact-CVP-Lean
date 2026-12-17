import ExactCVP.ReleaseRiseLoopDescent

/-! # Decoding the live descriptors, child and exited memory -/
namespace CVPRelease.RiseLoop

open LinftySVP.Algorithm (Program State Memory)
open LinftySVP.Algorithm.Structured (SameOutside)
open SpineLaw (Table rank kernel confidence Width)
open SpineRAM (readFrame top readBackwards)
open RecPlan (fair)
open CVPRelease.Flow (Exit)
open RSA.RAM.Lib

variable {m n j unit : ℕ} {x : Input m n} {P body : Program} {entry s z : State}
  {xs : Table} {μ : PMF (Exit Table)}

/-- Observation from four registers and the row words. -/
def childRank (v : ℕ → ℤ) := (v 176).toNat - (v 174).toNat
def child (v : ℕ → ℤ) := SpineLaw.erase (readRows (childRank v) v)

theorem Output.child_eq (o : Output x body entry unit xs z) : child z.mem = xs := by
  rw [child,childRank,o.ports.2.2.2.2.2.2.2,o.table.1,SpineLaw.erase_read o.width]

/-- Everything outside low working registers and the allocated part of
the incoming clean region agrees on exit. The slot itself may temporarily
borrow these locations. -/
def changes (first last : ℕ) : Finset ℕ :=
  ((Finset.range 257) \ {160,161,162,163,165,166,205}) ∪ Finset.Ico first last

theorem Output.frame (o : Output x body entry unit xs z) (h : Start x entry) :
    SameOutside (changes x.firstFree (free z.mem)) entry.mem z.mem := by
  intro i out
  simp only [changes,Finset.mem_union,Finset.mem_sdiff,Finset.mem_range,Finset.mem_insert,
    Finset.mem_singleton,Finset.mem_Ico] at out
  by_cases low : i < 257
  · have k : i = 160 ∨ i = 161 ∨ i = 162 ∨ i = 163 ∨ i = 165 ∨ i = 166 ∨ i = 205 := by omega
    have a := o.bank.metadata
    have b := h.metadata
    rcases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [a.ambient,b.ambient]
    · rw [a.rank,b.rank]
    · rw [a.columns,b.columns]
    · rw [a.denominator,b.denominator]
    · rw [a.records,b.records]
    · rw [a.cache,b.cache]
    · rw [o.current.loaded.rank,h.output.rank]
  · by_cases old : i < x.firstFree
    · exact o.bank.prior i (by omega) old
    · rw [o.bank.clean i (by omega),h.clean i (by omega)]

theorem Complete.physical_law (c : Complete x P body entry unit μ) :
    μ.map (fun e => child e.state.mem) =
      (RecPlan.build fair n (6 + Regime.logarithm n) x.A x.t x.variance).map SpineLaw.erase := by
  change _ = (RecPlan.build fair n (confidence n) x.A x.t x.variance).map SpineLaw.erase
  rw [← (SpineLaw.output c.start.output c.start.variance c.start.value x.t
    (confidence n)).live,← c.stage.law,PMF.map,PMF.map]
  exact Flow.bind_on fun e he => congrArg PMF.pure (c.output e he).child_eq

theorem Start.dist (h : Start x entry) (hj : j < x.frames.length) :
    x.dist j = SpineLaw.finalTable fair x.A x.t (confidence n)
      ((readBackwards n entry.mem).take ((entry.mem 218).toNat - j)) := by
  have len : entry.mem 218 = (x.frames.length : ℤ) := h.output.count
  rw [h.readback,len,Int.toNat_natCast,List.take_reverse,
    show x.frames.length - (x.frames.length - j) = j by omega]
  rfl

variable {hj : j+1 < x.frames.length}

theorem Request.child_eq (r : Request x P entry unit j hj xs s) : child s.mem = xs := by
  rw [child,childRank,r.current.loaded.cols,r.current.loaded.cut,
    Int.toNat_natCast,Int.toNat_natCast,← Spine.Frame.remaining_eq,
    r.bank.table.readback r.width,SpineLaw.erase_read r.width]

/-- Read the pair directly off the physical array at slot entry. The test
has consumed the later record, so the earlier one starts at cursor minus six. -/
theorem Request.records (r : Request x P entry unit j hj xs s) (h : Start x entry) :
    let a := (s.mem 217).toNat
    readFrame n s.mem a = x.frames[j+1] ∧
    readFrame n s.mem (a-6) = x.frames[j]'(Nat.lt_of_succ_lt hj) := by
  intro a
  have here : a = top x.d (j+1) := by unfold a; rw [r.current.loaded.ptr, Int.toNat_natCast]
  rw [here,show top x.d (j+1)-6 = top x.d j by rw [SpineRAM.top_succ,Nat.add_sub_cancel]]
  have tr := h.schedule.trace
  have atRow (i : ℕ) (hi : i < x.frames.length) :
      readFrame n s.mem (top x.d i) = x.frames[i] := by
    refine SpineRAM.read_frame (r.current.rows i hi)
      (SpineRAM.value_eq (h.schedule.ctx hi).positive (h.schedule.value hi)) ?_
      (r.current.rows.successor tr i hi)
    intro q eq
    obtain ⟨lt,edge,_⟩ := r.current.rows.adjacent tr i hi (by rw [eq]; simp)
    rw [Option.some.inj (eq.symm.trans edge.variance)]
    exact (h.schedule.ctx lt).positive
  exact ⟨atRow _ hj, atRow _ (Nat.lt_of_succ_lt hj)⟩

theorem Request.actual (r : Request x P entry unit j hj xs s) (h : Start x entry) :
    let a := (s.mem 217).toNat
    let f := readFrame n s.mem (a-6)
    let g := readFrame n s.mem a
    Spine.Follows f g ∧ Width g.remaining (child s.mem) ∧
    child s.mem ∈ (SpineLaw.finalTable fair x.A x.t (confidence n)
      ((readBackwards n entry.mem).take ((entry.mem 218).toNat - (j+1)))).support ∧
    x.emit j hj xs = kernel fair x.A x.t (6 + Regime.logarithm n) f g (child s.mem) := by
  dsimp only
  rw [(r.records h).1,(r.records h).2,r.child_eq,← h.dist hj]
  exact ⟨r.parent.follows,r.width,r.member,rfl⟩

/-- The same physical observation works immediately after an emission. The
slot is free to clobber the old descriptor, so the output rank comes from
the request. -/
theorem Turn.outgoing {u : State} {e : Exit Table}
    (t : Turn x P body entry unit j hj xs s u e z) :
    let l := (u.mem 176).toNat
    Width l e.value ∧ readRows l e.state.mem = SpineLaw.read l e.value ∧
    WordsAt e.state.mem (base e.state.mem) (ForestArgs.rowWords (SpineLaw.read l e.value)) ∧
    readRows l z.mem = readRows l e.state.mem := by
  intro l
  have w : Width l e.value := by
    rw [show l = x.frames[j+1].cols by
      unfold l; rw [t.request.current.loaded.cols,Int.toNat_natCast]]
    exact SpineLaw.kernel_width t.support
  have b := t.returned.table
  exact ⟨w,b.readback w,(b.typed w).1,by rw [t.again.same]⟩

#print axioms childRank
#print axioms child
#print axioms Output.frame
#print axioms Complete.physical_law
#print axioms Request.actual
#print axioms Turn.outgoing
end CVPRelease.RiseLoop
