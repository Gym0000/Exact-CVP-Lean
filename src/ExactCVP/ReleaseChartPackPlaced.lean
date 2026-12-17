import ExactCVP.ReleaseChartPackRuns

/-! # The live caller, variance stores, and the frame at every tick -/

namespace CVPRelease.ChartPack

open LinftySVP.Algorithm (Memory bits addressBits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LevelReuse (Cache)
open Edge (ExactRun)

variable {d r c : ℕ} {a : Plan d r c} {C : Cache (15*d+r)} {W : Window}
    {s u : Memory}

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
variable {P : Program} {z y : State} {k : ℕ}

theorem Plan.next_eq (a : Plan d r c) : a.next = a.F+c*(15*d+r)+4*c := by
  unfold Plan.next Plan.pairs Plan.delta Plan.target
  omega

theorem Plan.front_le (a : Plan d r c) : a.F ≤ a.next := by rw [a.next_eq]; omega

/-- Above the bank, the write set is exactly the reservation. -/
theorem high_iff {i : ℕ} (hi : 256 < i) :
    i ∈ writes a ↔ a.F ≤ i ∧ i < a.next := by
  simp only [writes,entryWrites,Finset.mem_union,mem_canonical,mem_copy,mem_header,mem_diag,
    mem_variance,publication,Finset.mem_insert,Finset.mem_singleton,
    Plan.next,Plan.pairs,Plan.delta,Plan.target]
  omega

theorem reserved {i : ℕ} (lo : 140 ≤ i) (up : i ≤ 199)
    (ne : i ≠ 155) (np : i ≠ 157) (ns : i ≠ 158) : i ∉ writes a := by
  have high := a.front
  simp only [writes,entryWrites,Finset.mem_union,mem_canonical,mem_copy,mem_header,mem_diag,
    mem_variance,publication,Finset.mem_insert,Finset.mem_singleton,
    Plan.pairs,Plan.delta,Plan.target]
  omega

structure Frame (a : Plan d r c) (C : Cache (15*d+r)) (s u : Memory) : Prop where
  cache : CacheRAM.Materialized a.g C u
  registers : ∀ i, 140 ≤ i → i ≤ 199 → i ≠ 155 → i ≠ 157 → i ≠ 158 → u i = s i
  older : ∀ i, 256 < i → i < a.F → u i = s i
  beyond : ∀ i, a.next ≤ i → u i = s i

theorem frame (h : Input a C s) (fr : SameOutside (writes a) s u) : Frame a C s u := by
  have old (i : ℕ) (hi : 256 < i) (lt : i < a.F) :=
    fr i (by rw [high_iff hi]; omega)
  refine ⟨keepCache (a:=a) h.cache fr (fun i hi lt => by rw [high_iff (by omega)]; omega),
    fun _ lo up b p st => fr _ (reserved lo up b p st),old,fun i hi => fr i ?_⟩
  have := a.front_le
  have := a.front
  rw [high_iff (by omega)]
  omega

theorem Frame.clean (f : Frame a C s u) (h : Guest.Clean a.F s) : Guest.Clean a.next u := by
  intro i hi
  rw [f.beyond _ hi]
  exact h _ (a.front_le.trans hi)

def fee (a : Plan d r c) (C : Cache (15*d+r)) (pc : ℕ) :=
  (a.window C).unit (pc+231) * ticks a C

abbrev Charged (a : Plan d r c) (C : Cache (15*d+r)) (P : Program) (z y : State) (k : ℕ) :=
  PickRow.Charged (a.window C) P text z y k (ticks a C) (fee a C z.pc) (writes a)

structure Execution (a : Plan d r c) (C : Cache (15*d+r)) (P : Program) (z y : State) (k : ℕ) :
    Prop where
  input : Input a C z.mem
  paid : Charged a C P z y k
  output : Output a C y.mem
  split : ∃ v w : State, ∃ i j, k = i+(j+5) ∧
    PickRow.Return (a.window C) entryText z v i (entryWrites a) ∧
    i ≤ entryTicks a ∧ Entry a C v.mem ∧
    VarianceRAM.Execution (a.window C) (v.pc+110) P v w (a.fields C) a.bases (a.H C)
      a.precision j ∧
    PrefixIn VarianceRAM.text v.mem j (varianceArea a.pairs c) ∧
    VarianceRAM.Schedule P (v.pc+48) v (a.fields C) a.bases 0 j ∧
    PickRow.Return (a.window C) (block publishOps) w y 5 publication

theorem placed (h : Input a C z.mem) (live : z.halted = false)
    (site : At P z.pc (image z.pc)) : ∃ y k, Execution a C P z y k := by
  change At P z.pc (fragment ctl (lowered (.seq entryText
    (.seq VarianceRAM.text (block publishOps)))) z.pc) at site
  obtain ⟨m,i,path,ci,entry,f,wr⟩ := entry_runs h
  obtain ⟨v,e,first⟩ := PickRow.returning live path f wr
  subst m
  have pos : At P v.pc (fragment ctl (lowered VarianceRAM.text) v.pc) := by
    rw [first.pc]
    exact site.second.first
  have lay := a.layout C
  obtain ⟨w,j,all⟩ := VarianceRAM.placed lay entry.source entry.fit first.live
  have scan := all P pos _ le_rfl
  have tight : PrefixIn VarianceRAM.text v.mem j (varianceArea a.pairs c) := by
    obtain ⟨_,_,other,_,_,_,pre⟩ := variance_runs lay entry.source entry.fit
    rwa [Attempt.steps_unique scan.path other]
  have keep := (RSA.RAM.Lib.Scalar.Trace.mk scan.path tight).frame
  have second : PickRow.Return (a.window C) VarianceRAM.text v w j (varianceArea a.pairs c) :=
    ⟨first.live,scan.path,scan.pc,scan.live,keep,tight,fun host code L fit =>
      (all host code L fit).span⟩
  obtain ⟨b,n,last,_,pub,fr,pre⟩ := publish_run a C scan.result
  have cnt : GaussRAM.Counted (block publishOps) w.mem 5 (fun _ => True) :=
    GaussRAM.Counted.of_block publishOps rfl trivial
  have eq : n = 5 := by
    obtain ⟨_,five,_⟩ := cnt.exact_of_runs (publish_run a C scan.result)
    exact Attempt.steps_unique last five
  subst n
  obtain ⟨y,e,ret⟩ := PickRow.returning scan.live last fr pre
  subst b
  have chain := first.seq (second.seq ret)
  have bd : i+(j+5) ≤ ticks a C := Nat.add_le_add ci (Nat.add_le_add_right scan.count 5)
  exact ⟨y,_,h,chain.charge clean bd le_rfl site,finish entry keep scan.result fr pub,
    v,w,i,j,rfl,first,ci,entry,scan,tight,scan.schedule lay entry.fit first.live pos,ret⟩

theorem Execution.prefixFrame (e : Execution a C P z y k) (j : ℕ) (hj : j ≤ k)
    (v : State) (hv : v ∈ (run P j z).support) : Frame a C z.mem v.mem :=
  frame e.input (e.paid.during hj hv)

theorem Execution.finalFrame (e : Execution a C P z y k) : Frame a C z.mem y.mem :=
  frame e.input e.paid.frame

#print axioms high_iff
#print axioms placed
#print axioms Execution.prefixFrame

end CVPRelease.ChartPack
