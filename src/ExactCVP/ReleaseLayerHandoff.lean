import ExactCVP.ReleaseLayerRead

/-!
# Handoff to the original-rank forest

Set the actual root reservation address only after charging and writing
the shared arrays. All old rows precede that reservation.
-/
namespace CVPRelease.LayerTables
open LinftySVP.Algorithm (Program State Memory)
open ForestArgs (Args)
open ForestLoop (Batch)
open GramCore (Data Column)
open GramRebase (cache Represents)
open Spec (Basis Coeff)
open PickScan (Fraction)
open FlagImage (Local)
open WeightFrame (frontier records sumBase)
open RSA.RAM.Lib (WordsAt vw)
open scoped RSA.Machine.Primitives
open CVP

variable {m k G : ℕ} {x : Args} {p : Fraction} {Q : ℚ} {P : Program}
    {s v u z : State} {X : Data m (15*x.d+x.tail)} {y : Column m} {D : ℤ}
    {xs : List (Coeff (15*x.d+x.tail-k))}
    {A : Basis m (15*x.d+x.tail)} {t : Fin m → ℚ}
    {h : Context x p G xs.length m k}

def bump : List Transfers.Link := [(r[146],r[113])]
def exit (pc : ℕ) := Transfers.program bump pc

theorem exit_length (pc : ℕ) : (exit pc).length = 2 := (Transfers.length ..).trans rfl

structure Handoff (x : Args) (X : Data m (15*x.d+x.tail)) (y : Column m) (D : ℤ)
    (k G : ℕ) (xs : List (Coeff (15*x.d+x.tail-k))) (p : Fraction) (Q : ℚ)
    (h : Context x p G xs.length m k) (s z : State) : Prop where
  made : ∃ v, Finished x X y D k G xs p Q h s v ∧
    ∀ i, i ≠ 20 → i ≠ 146 → z.mem i = v.mem i
  input : ForestArgs.Input (reposition x (plan x p G xs.length m k h).next) z.mem
  clean : Guest.Clean (plan x p G xs.length m k h).next z.mem

theorem deliver (out : Finished x X y D k G xs p Q h s v)
    (input : ForestArgs.Input x s.mem) (live : v.halted = false)
    (site : Guest.Placed P v.pc (exit v.pc)) :
    ∃ z, Local P v z (Transfers.price bump (plan x p G xs.length m k h).next.size) ∧
      z.pc = v.pc+2 ∧ Handoff x X y D k G xs p Q h s z := by
  have valid : Transfers.valid bump := by simp [Transfers.valid,bump,Transfers.src,Transfers.dest]
  have small : Transfers.bounded bump (plan x p G xs.length m k h).next.size v.mem := by
    simp only [Transfers.bounded,bump,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
      implies_true,and_true]
    change LinftySVP.Algorithm.bits (v.mem 113) ≤ _
    rw [out.chart.next];exact le_rfl
  obtain ⟨z,r,mv,read⟩ := Transfers.execute valid small live site
  have same (i : ℕ) (h1 : i ≠ 20) (h2 : i ≠ 146) : z.mem i = v.mem i :=
    r.frame _ (by simp [Transfers.touched,Transfers.writes,bump,Transfers.dest,h1,h2])
  have prior (i : ℕ) (hi : 140 ≤ i ∧ i ≤ 147 ∧ i ≠ 146) : z.mem i = s.mem i :=
    (same _ (by omega) hi.2.2).trans (out.keep.1 i (by omega))
  have step : z.mem 146 = v.mem 113 := read (r[146],r[113]) (by decide)
  refine ⟨z,mv,r.next,⟨v,out,same⟩,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,step.trans out.chart.next,?_⟩
    all_goals rw [prior _ (by decide)]
    exacts [input.rank,input.current,input.depth,input.exponent,input.index,input.confidence,input.mode]
  · intro i big
    have := (plan x p G xs.length m k h).front.trans_le
      ((plan x p G xs.length m k h).front_le.trans big)
    exact (same i (by omega) (by omega)).trans (out.clean i big)

theorem Handoff.fixed (out : Handoff x X y D k G xs p Q h s z) :
    z.mem 150 = (xs.length:ℤ) ∧
    (∀ i, i = 148 ∨ i = 149 ∨ (160 ≤ i ∧ i < 200) → z.mem i = s.mem i) ∧
    (∀ i, 256 < i → i < x.f → z.mem i = s.mem i) := by
  obtain ⟨_,a,eq⟩ := out.made
  exact ⟨(eq _ (by decide) (by decide)).trans a.keep.2.2,
    fun i hi => (eq _ (by omega) (by omega)).trans (a.keep.1 _ (by omega)),
    fun i lo hi => (eq _ (by omega) (by omega)).trans (a.keep.2.1 _ lo hi)⟩

theorem Handoff.shared (out : Handoff x X y D k G xs p Q h s z)
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (canonical : cache D X y = LevelReuse.prepare A t) (valid : x.Valid)
    (pos : 0 < Q) (eq : (p.num:ℚ)/p.den = Q) (ne : 0 < xs.length) :
    let a := plan x p G xs.length m k h
    let q := TreeHead.reader A h.cut t Q x.n x.i x.j xs ne
    let b := ports x p G xs.length m k h
    FreshForest.Shared true (Batch.fromArgs (reposition x a.next)) b q z.mem := by
  intro a q b
  obtain ⟨v,r,preserved⟩ := out.made
  obtain ⟨bank,sums,rows,values,_⟩ := r.reader rep full pos eq ne
  have space := fit x p G xs.length m k h (q:=q) rfl (le_refl a.next)
  have keep {ptr : ℕ} {words : List ℤ} (hi : 256 < ptr) (old : WordsAt v.mem ptr words) :
      WordsAt z.mem ptr words :=
    fun i => (preserved _ (by omega) (by omega)).trans (old i)
  have cs : 256 < b.sums := space.sumsHigh
  have cr : 256 < b.table := space.tableHigh
  have cv : 256 < b.qs := space.qsHigh
  have high := a.front
  have held := bank.keep (u:=z.mem) (fun i lo _ => preserved i (by omega) (by omega))
  refine ⟨⟨rfl,full,pos,valid.1⟩,space,?_,keep cs sums,keep cr rows,keep cv values,?_⟩
  · exact ⟨held.children,held.sums,held.table,held.rank,held.orig,held.rows,held.cut,
      held.pairs,held.stride⟩
  · change TreeHead.Cached.Chart _ _ _
    have lines := r.chart.lines
    have targets := r.chart.targets
    rw [canonical] at lines targets
    refine ⟨high,?_,keep ((by decide : 256 < 257).trans high) lines,
      keep (ptr:=a.target) (by unfold ChartPack.Plan.target;omega) targets⟩
    change a.F + k*(15*x.d+x.tail) + k ≤ a.next
    rw [ChartPack.Plan.next_eq];omega

#print axioms exit
#print axioms deliver
#print axioms Handoff.fixed
#print axioms Handoff.shared
end CVPRelease.LayerTables
