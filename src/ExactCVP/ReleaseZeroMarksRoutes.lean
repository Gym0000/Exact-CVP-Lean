import ExactCVP.ReleaseZeroMarksJoin

/-! # The real route continuation

The seed starts one cell past 219, so even a cursor of 257 is legal for
the tape writer. The two arrays following it hold chronological path words
and the decoder's seed offsets. The offsets are internal to the decoder.
The mark array is still addressed solely by the row header.
-/

namespace CVPRelease.ZeroMarks

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LeafBatch (Row Header)
open CVPRelease.Flow (Segment Exit)
open CVP.BinaryFiber
open Guest (Clean)

open Front (recordBits)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {C p k u : ℕ} {m v : Memory}

/-- These optional caller parameters are needed only to execute routing. -/
structure Shape (p k : ℕ) (m : Memory) : Prop where
  group : m 18 = (p : ℤ)
  depth : m 19 = (k : ℤ)

structure RouteInput (C p k u : ℕ) (m : Memory) : Prop extends Shape p k m where
  cursor : m 219 = (C : ℤ)
  count : m 100 = (u : ℤ)

def seedAddr (C : ℕ) := C+1
def pathAddr (C p k u : ℕ) := seedAddr C + recordBits 0 p k*u
def auxAddr (C p k u : ℕ) := pathAddr C p k u + u
def free (C p k u : ℕ) := auxAddr C p k u + u

/-- Compute the number of route coins from the count and both shape words. -/
def seedOps : Ops :=
  [.const r[207] 1, .add r[200] r[219] r[207], .add r[202] r[18] r[207],
   .add r[203] r[19] r[207], .mul r[201] r[203] r[202], .mul r[201] r[201] r[100]]

/-- Use the writer's actual exclusive end in 208. The decoder has no
payload to skip. Register 207 is the next clean allocation address. -/
def pathOps : Ops :=
  [.const r[201] 0, .add r[202] r[18] r[201], .add r[203] r[19] r[201],
   .add r[204] r[100] r[201], .add r[205] r[208] r[201],
   .add r[206] r[205] r[204], .add r[207] r[206] r[204]]

def decode : Text := .seq (block pathOps) RouteTape.listText
def routes : Text := .seq (block seedOps) (.seq TapeRAM.tapeText decode)
def full (yes : Text) : Text := .seq (gate yes) routes
def routeTicks (p k u : ℕ) :=
  6 + (TapeRAM.tapeTicks (recordBits 0 p k*u) + (7 + RouteTape.listTicks p k u))

def routeWindow (C p k u : ℕ) :=
  RouteTape.listWindow (seedAddr C) (pathAddr C p k u) (auxAddr C p k u) 0 p k u

def routeCost (C p k u L : ℕ) := rate (routeWindow C p k u) L * routeTicks p k u

def setupSet := rg 200 9
def decodeSet (C p k u : ℕ) :=
  setupSet ∪ RouteTape.listWrites (pathAddr C p k u) (auxAddr C p k u) u
def routeSet (C p k u : ℕ) :=
  setupSet ∪ (TapeRAM.tapeWrites (seedAddr C) (recordBits 0 p k*u) ∪ decodeSet C p k u)

theorem decode_size : (lowered decode).size = 54 := rfl
theorem routes_size : (lowered routes).size = 75 := rfl
theorem full_size (yes : Text) :
    (lowered (full yes)).size = 9 + (lowered yes).size + 75 := by
  change (lowered (gate yes)).size + 75 = _
  rw [gate_size]

theorem route_out {i : ℕ} (hi : 256 < C)
    (b : i = 100 ∨ i = 102 ∨ i = 219 ∨ i = 248 ∨ i = 18 ∨ i = 19 ∨
      (256 < i ∧ (i ≤ C ∨ free C p k u ≤ i))) : i ∉ routeSet C p k u := by
  simp only [routeSet,decodeSet,setupSet,TapeRAM.tapeWrites,TapeRAM.descriptors,
    TapeRAM.writerRegs,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
    RouteTape.mem_listWrites,mem_rg,auxAddr,pathAddr,seedAddr]
  simp only [free,auxAddr,pathAddr,seedAddr] at b
  omega

theorem route_layout (p k u : ℕ) (hi : 256 < C) :
    RouteTape.Layout (seedAddr C) (pathAddr C p k u) (auxAddr C p k u) (recordBits 0 p k) u := by
  refine ⟨by unfold seedAddr; omega,by unfold pathAddr seedAddr; omega,
    by unfold auxAddr pathAddr seedAddr; omega,?_,apart_disjoint (.inl le_rfl)⟩
  apply Finset.disjoint_left.mpr
  simp only [RouteTape.outputs,Finset.mem_union,mem_rg,auxAddr,pathAddr]
  intros
  omega

theorem route_room (C p k u : ℕ) :
    let w := routeWindow C p k u
    free C p k u ≤ w.hi ∧ p+1 ≤ w.hi ∧ k+1 ≤ w.hi ∧ (k+1)*(p+1) ≤ w.hi := by
  intro w
  have room : RouteTape.Room w (seedAddr C) (pathAddr C p k u) (auxAddr C p k u) 0 p k u :=
    RouteTape.list_room
  have b := room.stride
  rw [Front.recordBits_eq,Nat.zero_add] at b
  exact ⟨room.marks,(Nat.le_mul_of_pos_left _ (Nat.succ_pos k)).trans b,
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos p)).trans b,b⟩

theorem RouteInput.frame {E : Finset ℕ} (a : RouteInput C p k u m)
    (fr : SameOutside E m v) (sub : E ⊆ routeSet C p k u) (hi : 256 < C) :
    RouteInput C p k u v := by
  have keep := fr.mono sub
  exact ⟨⟨(keep 18 (route_out hi (by omega))).trans a.group,
    (keep 19 (route_out hi (by omega))).trans a.depth⟩,
    (keep 219 (route_out hi (by omega))).trans a.cursor,
    (keep 100 (route_out hi (by omega))).trans a.count⟩

theorem seed_exact (hi : 256 < C) (a : RouteInput C p k u m) :
    ∃ v, Edge.ExactRun (routeWindow C p k u) (block seedOps) m v 6 setupSet ∧
      TapeRAM.Args v (seedAddr C) (recordBits 0 p k*u) ∧ RouteInput C p k u v := by
  let w := routeWindow C p k u
  obtain ⟨top,g,h,s⟩ := route_room C p k u
  change C+1+recordBits 0 p k*u+u+u ≤ w.hi at top
  have word (i : ℕ) (b : i ≤ w.hi) : addressBits i ≤ (w.env 0).width := address_word b
  have base := word C (by omega)
  have size := word u (by omega)
  have one : 1 ≤ (w.env 0).width := word 1 (by omega)
  have group := word p (Nat.le_of_succ_le g)
  have depth := word k (Nat.le_of_succ_le h)
  have next (i : ℕ) (b : i+1 ≤ w.hi) : bits ((i : ℤ)+1) ≤ (w.env 0).width := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (show bits ((i+1 : ℕ) : ℤ) ≤ (w.env 0).width from word _ b)
  have prod : bits (((k : ℤ)+1)*((p : ℤ)+1)) ≤ (w.env 0).width := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using
      (show bits (((k+1)*(p+1) : ℕ) : ℤ) ≤ (w.env 0).width from word _ s)
  have safe : safeBlock w seedOps m := by
    have := next p g
    have := next k h
    simp [seedOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,memoryAddresses,
      operands,Finsupp.update_apply,a.cursor,a.count,a.group,a.depth]
    omega
  have writes : writesIn setupSet seedOps m := by
    simp [seedOps,writesIn,Named.Op.lower,writeAddress,setupSet,mem_rg]
  have e := Edge.ExactRun.ofBlock seedOps safe writes
  refine ⟨_,e,⟨?_,?_⟩,a.frame e.frame Finset.subset_union_left hi⟩
  all_goals simp [seedOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,
    seedAddr,a.cursor,a.count,a.group,a.depth,Front.recordBits_eq]

theorem path_exact (hi : 256 < C) (a : RouteInput C p k u m)
    (b : TapeRAM.Prepared m (seedAddr C) (recordBits 0 p k*u)) :
    ∃ v, Edge.ExactRun (routeWindow C p k u) (block pathOps) m v 7 setupSet ∧
      RouteTape.Args v (seedAddr C) (pathAddr C p k u) (auxAddr C p k u) 0 p k u ∧
      v 207 = (free C p k u : ℤ) := by
  let w := routeWindow C p k u
  obtain ⟨top,g,h,_⟩ := route_room C p k u
  change pathAddr C p k u+u+u ≤ w.hi at top
  have word (i : ℕ) (b : i ≤ w.hi) : addressBits i ≤ (w.env 0).width := address_word b
  have size := word u (by omega)
  have group := word p (Nat.le_of_succ_le g)
  have depth := word k (Nat.le_of_succ_le h)
  have addr := word (pathAddr C p k u) (by omega)
  have stopEq : m 208 = (pathAddr C p k u : ℤ) := b.stop
  have endWord : bits ((pathAddr C p k u : ℤ)+u) ≤ (w.env 0).width := by
    rw [← Nat.cast_add]
    exact word (pathAddr C p k u+u) (by omega)
  have safe : safeBlock w pathOps m := by
    have room : 256 < w.hi := by unfold pathAddr seedAddr at top; omega
    simp [pathOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,memoryAddresses,
      operands,Finsupp.update_apply,stopEq,a.count,a.group,a.depth]
    omega
  have writes : writesIn setupSet pathOps m := by
    simp [pathOps,writesIn,Named.Op.lower,writeAddress,setupSet,mem_rg]
  refine ⟨_,Edge.ExactRun.ofBlock pathOps safe writes,⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩,?_⟩
  all_goals simp [pathOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,
    b.base,stopEq,a.count,a.group,a.depth,free,auxAddr]

structure Routed (C p k u : ℕ) (t : Seed p k u) (m : Memory) : Prop where
  tags : TapeRAM.Resident m (seedAddr C) t
  args : RouteTape.Args m (seedAddr C) (pathAddr C p k u) (auxAddr C p k u) 0 p k u
  decoded : RouteTape.Decoded m (seedAddr C) (pathAddr C p k u) (auxAddr C p k u)
    (recordBits 0 p k) u (SplitPaths.routes p k u t)
  next : m 207 = (free C p k u : ℤ)

theorem decode_exact {t : Seed p k u} (hi : 256 < C) (a : RouteInput C p k u m)
    (b : TapeRAM.Prepared m (seedAddr C) (recordBits 0 p k*u))
    (tags : TapeRAM.Resident m (seedAddr C) t) :
    ∃ v, Edge.ExactRun (routeWindow C p k u) decode m v (7+RouteTape.listTicks p k u)
      (decodeSet C p k u) ∧ Routed C p k u t v := by
  obtain ⟨v,e,args,next⟩ := path_exact hi a b
  have tv : TapeRAM.Resident v (seedAddr C) t := fun i =>
    (e.frame _ (by rw [setupSet,mem_rg,seedAddr]; omega)).trans (tags i)
  have lay := route_layout p k u hi
  obtain ⟨z,f,d⟩ := RouteTape.list_exact SplitPaths.blank lay RouteTape.list_room args
    (RouteTape.tagged_on tv)
  refine ⟨_,(e.enlarge Finset.subset_union_left).seq
    (f.toExactRun.enlarge Finset.subset_union_right),⟨?_,args.keep lay f.frame,d,?_⟩⟩
  · intro l
    exact (lay.preserve f.frame _ (mem_rg.mpr ⟨by omega,by omega⟩)).trans (tv l)
  · apply Eq.trans _ next
    apply f.frame
    rw [RouteTape.mem_listWrites]
    have := lay.paths
    have := lay.marks
    omega

theorem decode_runs {t : Seed p k u} (hi : 256 < C) (a : RouteInput C p k u m)
    (b : TapeRAM.Prepared m (seedAddr C) (recordBits 0 p k*u))
    (tags : TapeRAM.Resident m (seedAddr C) t) :
    Runs (routeWindow C p k u) decode m (7+RouteTape.listTicks p k u)
      (decodeSet C p k u) (Routed C p k u t) := by
  obtain ⟨_,e,out⟩ := decode_exact hi a b tags
  exact e.runs out

#print axioms routes
#print axioms full
#print axioms routeTicks
#print axioms routeWindow
#print axioms routeCost
#print axioms route_layout
#print axioms seed_exact
#print axioms path_exact
#print axioms decode_runs

end CVPRelease.ZeroMarks
