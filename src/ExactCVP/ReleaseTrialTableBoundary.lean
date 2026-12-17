import ExactCVP.ReleaseTrialTableGate
import ExactCVP.ReleaseTrialTableLookup
import ExactCVP.ReleaseTrialTableMeter

/-! # Boundary executions inside the compiled image

These are raw machine tests. They do not require a history that happens to
produce a particular pair of grid lengths. The pre-existing memory and the
consumer are arbitrary. Only the input words are initialized.
-/
namespace CVPRelease.TrialTable.Boundary
open LinftySVP.Algorithm (Memory Program State run)
open RSA.RAM.Lib (WordsAt)
open CVP.Parameters (paper)
open LargeGate (Main)
open TurnTable (Inputs Resident)

noncomputable def ports (v : Memory) (a b : ℕ) : Memory :=
  (((((v.update 131 258).update 132 a).update 119 (258+2*a:ℕ)).update 115 b).update 125
    (copies paper 4)).update 212 (258+2*a+2*b:ℕ)

theorem ports_ok (v : Memory) (a b : ℕ) :
    Inputs 258 a (258+2*a) b 128 (ports v a b) ∧
    ports v a b 212 = ((258+2*a+2*b:ℕ):ℤ) := by
  have rep : copies paper 4 = 128 := by decide
  constructor
  · constructor <;> simp [ports,rep,Finsupp.update_apply]
  · simp [ports,Finsupp.update_apply]

theorem ports_high (v : Memory) (a b i : ℕ) (hi : 258 ≤ i) : ports v a b i = v i := by
  simp only [ports,Finsupp.update_apply]
  split_ifs <;> omega

variable (body : Main) (S Z : Program) (v : Memory) (time peak : ℕ)

theorem raw (a b : ℕ) :
    let s : State := ⟨TrialGate.start S,ports v a b,false,time,peak⟩
    ∃ z, TurnTable.Placed (compile body paper S Z) s z 258 a (258+2*a) b 128 (258+2*a+2*b) ∧
      z.pc = start S := by
  intro s
  obtain ⟨args,free⟩ := ports_ok v a b
  obtain ⟨z,p,_⟩ := TurnTable.placed_run (x := s) (P := compile body paper S Z)
    (by omega : 258 ≤ 258+2*a+2*b) args free rfl (table_site body paper S Z)
  exact ⟨z,p,p.pc.trans (skip S)⟩

/-- An empty cold input, including a nonempty hot axis, writes just the
fallback. The first unallocated cell and cell 257 retain arbitrary data. -/
theorem empty_cold (b : ℕ) :
    let s : State := ⟨TrialGate.start S,ports v 0 b,false,time,peak⟩
    let f := 258+2*b
    ∃ z, run (compile body paper S Z) 24 s = PMF.pure z ∧ z.pc = start S ∧
      z.mem 150 = (f:ℤ) ∧ z.mem 151 = 1 ∧ z.mem 212 = ((f+3:ℕ):ℤ) ∧
      slot z.mem 0 = TurnTable.fallback ∧ z.mem 257 = s.mem 257 ∧ z.mem (f+3) = v (f+3) := by
  intro s f
  obtain ⟨z,p,pc⟩ := raw body S Z v time peak 0 b
  have keep := TurnTable.preserved (by omega) p.path.frame
  have len : TurnTable.count 0 b 128 = 1 := by simp [TurnTable.count]
  have dur : TurnTable.ticks 0 b 128 = 24 := by simp [TurnTable.ticks_eq]
  have law := p.law
  have num := p.out.length
  have top := p.out.next
  rw [dur] at law
  rw [len] at num top keep
  exact ⟨z,law,pc,p.out.base,num,top,(zero_at p.out).2,keep.earlier 257 le_rfl (by omega),
    (keep.later (f+3) (by unfold f; omega)).trans (ports_high _ _ _ _ (by unfold f; omega))⟩

/-- No hot action is emitted even though the repetition register is 128. -/
theorem empty_hot (a : ℕ) :
    let s : State := ⟨TrialGate.start S,ports v a 0,false,time,peak⟩
    ∃ z, run (compile body paper S Z) (24+15*a) s = PMF.pure z ∧ z.pc = start S ∧
      z.mem 125 = 128 ∧ z.mem 151 = ((a+1:ℕ):ℤ) ∧
      (∀ i < a, slot z.mem i = TurnTable.direct 258 i) ∧ slot z.mem a = TurnTable.fallback ∧
      ((TurnTable.read z.mem).map TurnTable.Request.kind).count 0 = 1 := by
  intro s
  obtain ⟨z,p,pc⟩ := raw body S Z v time peak a 0
  have law := p.law
  have len := p.out.length
  simp only [TurnTable.ticks_eq,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] at law
  simp only [TurnTable.count,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] at len
  exact ⟨z,law,pc,p.out.args.copies,len,fun i hi => (direct_at p.out hi).2,
    (zero_at p.out).2,p.out.one_fallback⟩

/-- Two different representations of one cold value and a hot value.
The first destination cell deliberately contains a negative word. -/
noncomputable def fractions (u : Memory) : Memory :=
  ((((((u.update 258 2).update 259 4).update 260 1).update 261 2).update 262 3).update 263 6
    ).update 264 (-17)

theorem inputs :
    let m := ports (fractions v) 2 1
    WordsAt m 258 (GridRAM.pack [(2,4),(1,2)]) ∧
    WordsAt m 262 (GridRAM.pack [(3,6)]) ∧ m 264 = -17 := by
  intro m
  have clear (i : ℕ) (h : 258 ≤ i) : m i = fractions v i := ports_high _ _ _ i h
  change WordsAt m 258 [2,4,1,2] ∧ WordsAt m 262 [3,6] ∧ _
  simp only [RSA.RAM.Lib.Compose.wordsAt_cons]
  norm_num [clear, fractions, Finsupp.update_apply, RSA.RAM.Lib.WordsAt]

theorem duplicates :
    let s : State := ⟨TrialGate.start S,ports (fractions v) 2 1,false,time,peak⟩
    ∃ z, run (compile body paper S Z) 5174 s = PMF.pure z ∧ z.pc = start S ∧
      z.mem 150 = 264 ∧ z.mem 151 = 259 ∧ z.mem 212 = 1041 ∧
      s.mem 264 = -17 ∧ z.mem 264 = 1 ∧
      GridArgs.ratioAt z.mem 258 = GridArgs.ratioAt z.mem 260 ∧
      slot z.mem 0 = TurnTable.direct 258 0 ∧ slot z.mem 1 = TurnTable.direct 258 1 ∧
      slot z.mem 2 = TurnTable.fallback ∧
      (∀ q < 128, slot z.mem (3+q) = TurnTable.trial 258 262 0 0 ∧
        slot z.mem (131+q) = TurnTable.trial 258 262 1 0) ∧
      ∀ fuel, run (compile body paper S Z) (5174+fuel) s = run (compile body paper S Z) fuel z := by
  intro s
  obtain ⟨l,r,dirty⟩ := inputs v
  obtain ⟨args,free⟩ := ports_ok (fractions v) 2 1
  obtain ⟨z,p,law,xs,_,_⟩ := TurnTable.placed_arrays (x := s) (P := compile body paper S Z)
    (by decide : 258 ≤ 264) args free
    (Resident.before l (by decide) (by decide)) (Resident.before r (by decide) (by decide))
    rfl (table_site body paper S Z)
  have out : TurnTable.Result 258 2 262 1 128 264 z.mem := p.out
  refine ⟨z,law,p.pc.trans (skip S),out.base,out.length,out.next,dirty,?_,?_,
    (direct_at out (by decide : 0 < 2)).2,(direct_at out (by decide : 1 < 2)).2,
    (zero_at out).2,?_,p.resume⟩
  · have word := signed_at out.table (k := 0) (by rw [TurnTable.requests_length]; decide)
    exact word.1
  · have x0 := (GridRAM.pack_iff _).mp xs 0 (by decide)
    have x1 := (GridRAM.pack_iff _).mp xs 1 (by decide)
    change z.mem 258 = 2 ∧ z.mem 259 = 4 at x0
    change z.mem 260 = 1 ∧ z.mem 261 = 2 at x1
    norm_num [GridArgs.ratioAt_eq,x0.1,x0.2,x1.1,x1.2]
  · intro q hq
    have fst := copy_at out (by decide : 0 < 2) (by decide : 0 < 1) hq
    have snd := copy_at out (by decide : 1 < 2) (by decide : 0 < 1) hq
    exact ⟨by simpa using fst.2,by simpa [← Nat.add_assoc] using snd.2⟩

#print axioms raw
#print axioms empty_cold
#print axioms empty_hot
#print axioms inputs
#print axioms duplicates
end CVPRelease.TrialTable.Boundary
