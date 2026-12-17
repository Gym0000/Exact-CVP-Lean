import ExactCVP.ReleaseEmptyTreeCoins

/-! # Boundary executions with actual host images and earlier signed words -/

namespace CVPRelease.EmptyTree
open LinftySVP.Algorithm (Memory Program State run run_add bits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP CVP.BinaryFiber CVP.IntegerAveraging
open FlagImage (Stage Local)
open CVPRelease.Flow (Exit Segment)
open Guest (Clean)

theorem no_arrivals (a : Args) (hu : a.u = 0) (x : a.Label) :
    a.tapeLen = 0 ∧ a.paths x.2 = [] ∧ a.roots x = [] := by
  have empty (α : Type) (f : Fin a.u → α) : List.ofFn f = [] :=
    List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn,hu])
  have eq : a.paths x.2 = List.ofFn ((a.batch x.1).route x.2) :=
    ((a.batch x.1).route_order x.2).symm
  refine ⟨by rw [Args.tapeLen,hu,Nat.mul_zero],eq.trans (empty _ _),?_⟩
  rw [a.signed]
  have rows : List.ofFn ((a.batch x.1).item x.2) = [] := empty _ _
  rw [rows]
  change List.take a.B ([] : List (Vec a.n)) = []
  exact List.take_nil

theorem no_quota (a : Args) (h : a.B = 0) (x : a.Label) :
    a.roots x = [] ∧ a.copyTicks x = 13 := by
  have none : a.roots x = [] := List.eq_nil_of_length_eq_zero (by have := a.cap x; omega)
  rw [Args.copyTicks,Args.words,none,List.length_nil,Nat.zero_mul]
  exact ⟨rfl,rfl⟩

namespace Tests
open LayerInit.Tests (initial)

/-- The inactive low registers and earlier high words are dirty. -/
def word (a : Args) (q : ℕ) : ℤ :=
  if q = 100 then a.d else if q = 101 then a.r else if q = 102 then a.j
  else if q = 103 then a.u else if q = 113 then a.p else if q = 116 then a.B
  else if q = 117 then a.old else if q = 118 then a.base else if q = 119 then a.left
  else if q = 150 then 0 else -7

noncomputable def memory (a : Args) : Memory :=
  Finsupp.onFinset (Finset.range a.p) (fun q => if q < a.p then word a q else 0)
    (by intro q hq; simp only [Finset.mem_range]; by_contra hn; simp [hn] at hq)

theorem input (a : Args) (hi : 265 ≤ a.p) : Input a (memory a) := by
  have eq (q : ℕ) (lt : q < a.p) : memory a q = word a q := by
    simp only [memory,Finsupp.onFinset_apply,ite_eq_left lt]
  refine ⟨eq 100 (by omega),eq 101 (by omega),eq 102 (by omega),eq 103 (by omega),
    eq 113 (by omega),eq 116 (by omega),eq 117 (by omega),eq 118 (by omega),
    eq 119 (by omega),eq 150 (by omega),hi,?_⟩
  intro i b
  simp [memory,not_lt.mpr b]

def small : Args := ⟨0,1,0,3,267,1,1,265,1⟩
def prior : List (Vec small.n) := [fun _ => -7]
def hit : small.Label := (0,fun i => decide (i.val ∈ [0,2,3,6]))
def miss : small.Label := (0,fun i => decide (i.val ∈ [1,3]))

theorem collision : small.paths hit.2 = [2,2,3] ∧ (small.roots hit).length = 1 ∧
    cw (small.roots hit) = [0] ∧ small.copyTicks hit = 21 := by decide

theorem separate : small.paths miss.2 = [0,2,4] ∧ (small.roots miss).length = 0 ∧
    small.copyTicks miss = 13 := by decide

theorem room : Room small prior (memory small) := by
  refine Room.of_quota (by decide) (by decide) rfl ?_ (by decide)
  rw [PeelRAM.words_iff]
  intro i l
  have a : i.val = 0 := by have := i.isLt; change i.val < 1 at this; omega
  have b : l.val = 0 := by have := l.isLt; change l.val < 1 at this; omega
  obtain rfl : i = ⟨0,by decide⟩ := Fin.ext a
  obtain rfl : l = ⟨0,by decide⟩ := Fin.ext b
  rfl

/-- On the very same input the collector can advance by one or zero.
Its only written high word before p is the new coefficient at 266. -/
theorem two_returns :
    let P := LayerInit.Tests.caller program 17
    let s := initial (memory small) 17
    ∃ μ, Stage P s (small.charge P.length 17) small.law (Returned small prior s) μ ∧
      Law small μ ∧
      (∃ z ∈ μ.support, z.value = hit ∧ z.state.pc = 1208 ∧ z.state.mem 117 = 2 ∧
        z.state.mem 119 = 0 ∧ z.state.mem 212 = 1 ∧ z.state.mem 265 = -7 ∧
        z.state.mem 266 = 0 ∧ z.state.mem 159 = -7 ∧ Clean (z.state.mem 113).toNat z.state.mem) ∧
      (∃ z ∈ μ.support, z.value = miss ∧ z.state.mem 117 = 1 ∧
        z.state.mem 212 = 0 ∧ z.state.mem 266 = -7) := by
  intro P s
  have site : At P s.pc (code s.pc) := LayerInit.Tests.placed program 17
  obtain ⟨v,out,final,copied,ret,delay,r⟩ := placed (s := s) (input small (by decide)) room rfl site
  refine ⟨_,r.stage,r.law,?_,?_⟩
  · have z := r.returned hit
    have old := z.input.stored
    have count := z.data.count
    change (ret hit).mem 117 = ((1+(small.roots hit).length : ℕ) : ℤ) at old
    rw [collision.2.1] at old count
    have table := z.controller.words
    rw [show cw (prior++small.roots hit) = cw prior ++ cw (small.roots hit)
      from List.flatMap_append,collision.2.2.1] at table
    have flat : WordsAt (ret hit).mem 265 [-7,0] := table
    rw [wordsAt_cons,wordsAt_cons] at flat
    refine ⟨_,mem_exits ret (duration small delay) hit,rfl,z.pc,old,z.input.remaining,count,
      flat.1,flat.2.1,z.bank (by decide) (by decide) (by decide),?_⟩
    change Clean ((ret hit).mem 113).toNat (ret hit).mem
    rw [z.input.free,Int.toNat_natCast]
    exact z.input.clean
  · have z := r.returned miss
    have old := z.input.stored
    have count := z.data.count
    change (ret miss).mem 117 = ((1+(small.roots miss).length : ℕ) : ℤ) at old
    rw [separate.2.1] at old count
    have untouched := z.high (q := 266) (by decide) (.inl (by decide))
      (.inr (by rw [Args.words,separate.2.1]; decide))
    exact ⟨_,mem_exits ret (duration small delay) miss,rfl,old,count,untouched⟩

def vacant : Args := ⟨1,1,2,0,265,0,0,265,2⟩
def zeroStride : Args := ⟨0,0,0,3,265,1,0,265,1⟩
def zeroHit : zeroStride.Label := (0,fun i => decide (i.val ∈ [0,2,3,6]))

theorem stride_zero : (zeroStride.roots zeroHit).length = 1 ∧ zeroStride.words zeroHit = 0 ∧
    zeroStride.copyTicks zeroHit = 13 := by decide

theorem vacant_run :
    let P := LayerInit.Tests.caller program 9
    let s := initial (memory vacant) 9
    ∃ μ, Stage P s (vacant.charge P.length 9) vacant.law (Returned vacant [] s) μ ∧
      MatrixDraw.Uses P s vacant.fixed 15 ∧ ∀ y ∈ μ.support,
        y.state.mem 119 = 1 ∧ y.state.mem 117 = 0 ∧
        Room (vacant.advance y.value) ([]++vacant.roots y.value) y.state.mem := by
  intro P s
  have site : At P s.pc (code s.pc) := LayerInit.Tests.placed program 9
  have enough : Room vacant [] s.mem :=
    Room.of_quota (by decide) (by decide) rfl (wordsAt_nil _ _) (by decide)
  obtain ⟨v,out,final,copied,ret,delay,r⟩ :=
    placed (s := s) (input vacant (by decide)) enough rfl site
  refine ⟨_,r.stage,r.coins site.first.first,?_⟩
  intro y hy
  obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  have z := r.returned x
  have old := z.controller.stored
  rw [(no_arrivals vacant rfl x).2.2] at old
  exact ⟨z.input.remaining,old,z.more (by decide) (by decide)⟩

/-- The actual program draws 15 matrix entries and 20 route bits.
The two levels of route digits are present even though quota is zero. -/
def mixed : Args := ⟨1,1,1,2,265,0,0,265,1⟩

theorem mixed_run :
    let P := LayerInit.Tests.caller program 31
    let s := initial (memory mixed) 31
    ∃ μ, Stage P s (mixed.charge P.length 31) mixed.law (Returned mixed [] s) μ ∧
      MatrixDraw.Uses P s mixed.fixed 35 ∧
      μ.map (fun y => decode mixed y.state.mem) = mixed.law ∧
      (∀ x : mixed.Label, ∃ y ∈ μ.support, decode mixed y.state.mem = x ∧
        y.state.mem 105 = 552 ∧ y.state.mem 248 = -7 ∧ y.state.mem 264 = -7 ∧
        y.state.mem 212 = 0 ∧ y.state.mem 119 = 0 ∧
        (∀ i : Fin 15, y.state.mem (552+i.val) = ((x.1 i ⟨0,by decide⟩).val : ℤ)) ∧
        (∀ i : Fin 32, y.state.mem (567+i.val) = 0) ∧
        (∀ i : Fin 20, y.state.mem (599+i.val) = Pilot.B.tag (x.2 i)) ∧
        readPaths mixed y.state.mem = mixed.paths x.2) := by
  intro P s
  have site : At P s.pc (code s.pc) := LayerInit.Tests.placed program 31
  have enough : Room mixed [] s.mem :=
    Room.of_quota (by decide) (by decide) rfl (wordsAt_nil _ _) (by decide)
  obtain ⟨v,out,final,copied,ret,delay,r⟩ :=
    placed (s := s) (input mixed (by decide)) enough rfl site
  refine ⟨_,r.stage,r.coins site.first.first,r.law.tape,fun x => ?_⟩
  have z := r.returned x
  have count := z.data.count
  rw [(no_quota mixed rfl x).1] at count
  have bank := z.frame 248 (writes_bank (by decide) (by decide)
    (protected_bank (by decide) (by decide)))
  have old := z.high (q := 264) (by decide) (.inl (by decide)) (.inl (by decide))
  refine ⟨_,mem_exits ret (duration mixed delay) x,z.data.label,z.data.ptr,bank,old,count,
    z.input.remaining,?_,?_,z.data.tape,z.data.paths⟩
  · intro i
    have eq := z.data.matrix i ⟨0,by decide⟩
    change (ret x).mem (552+i.val*1+0) = _ at eq
    rw [Nat.mul_one,Nat.add_zero] at eq
    exact eq
  · intro i
    have ge : 265 ≤ 567+i.val := by omega
    have lt : 567+i.val < mixed.stop := by change 567+i.val < 599; omega
    have fr := (r.online x.1).frame x.2
    have keep : (final x).mem (567+i.val) = (v x.1).mem (567+i.val) :=
      fr _ (route_high (a := mixed) (x := x) (by omega) (.inl lt))
    have c := copy_frame enough (r.copy x)
    have same := AppendRoots.outside c (q := 567+i.val) (by omega)
      (.inr ((enough.fits x).trans ge))
    have pre := (r.start.frame x.1) _ (prep_high (q := 567+i.val) (by omega)
      (.inr (by change 567 ≤ 567+i.val; omega)))
    exact ((r.reset x).frame _ (by rw [mem_restart]; omega)).trans
      (same.trans (keep.trans (pre.trans ((input mixed (by decide)).clean _ ge))))

#print axioms mixed_run
#print axioms collision
#print axioms separate
#print axioms two_returns
#print axioms stride_zero
#print axioms vacant_run
end Tests
end CVPRelease.EmptyTree
