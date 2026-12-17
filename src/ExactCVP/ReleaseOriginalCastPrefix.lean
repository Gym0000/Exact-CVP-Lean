import ExactCVP.ReleaseOriginalCastText

/-!
# Exact deterministic prefix for the original call

The same tick count and state witness the library frame and the host
execution. The random part begins at the physical successor of this text.
-/
namespace CVPRelease.OriginalCast

open LinftySVP.Algorithm (Program State Memory run run_add space)
open LinftySVP.Algorithm.Structured (At fragment SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open EndLeaf (short_at)
open Spec (Basis)
open SpineLaw (Rows rank)

variable {m n d a f g ch G k : ℕ} {B : Basis m n} {t : Fin m → ℚ} {q : ℚ}
    {C : Rows (rank B q)} {s z : State} {P : Program} {hd : 15*d ≤ n}

structure Prefix (hd : 15*d ≤ n) (h : Input B t q d a f g ch G C s)
    (w : Window) (k : ℕ) (z : State) : Prop where
  path : Edge.ExactRun w prefixText s.mem z.mem k (changes f (base B q C f))
  bound : k ≤ prefixPrice (h.context hd) t g ch s.pc
  link : Linked (h.context hd) t s z
  pc : z.pc = s.pc+760
  host : ∀ P, Guest.Placed P s.pc (LayerTables.prefixCode s.pc) →
    run P k s = PMF.pure z ∧ FlagImage.Local P s z (prefixPrice (h.context hd) t g ch s.pc)

theorem prefix_uniform (hn : 0 < n) (hd : 15*d ≤ n) (full : LinearIndependent ℚ B.col)
    (h : Input B t q d a f g ch G C s) : ∃ w k z, Prefix hd h w k z := by
  let e := widen hd
  have ctx := h.context hd
  have feed := h.feed hn hd
  have cells := materialized e h.cells
  have rep := represents e B t
  have ind := full_cast e full
  have pre := prefix_returns ctx feed h.addr cells rep ind h.positive h.value
  obtain ⟨z,mv,pc,link⟩ := LayerTables.prefix_run ctx feed h.addr cells rep ind h.positive
    h.value (short_at _ _)
  obtain ⟨w,k,path,le,host⟩ := pre.align (prefix_image s.pc) h.live mv
    (by rw [LayerTables.prefix_length,pc])
  have small := path.enlarge (prefix_subset ctx)
  change Edge.ExactRun w prefixText s.mem z.mem k (changes f (chart ctx).next) at small
  rw [base_eq] at small
  exact ⟨w,k,z,small,le,link,pc,host⟩

namespace Prefix
variable {w : Window} {h : Input B t q d a f g ch G C s} (r : Prefix hd h w k z)
include r

theorem words :
    z.mem 113 = (base B q C f:ℤ) ∧ z.mem 146 = (base B q C f:ℤ) ∧
    z.mem 150 = (C.length:ℤ) ∧ Guest.Clean (base B q C f) z.mem := by
  obtain ⟨v,out,keep⟩ := r.link.made
  rw [← base_eq (h.context hd)]
  exact ⟨(keep 113 (by decide) (by decide)).trans out.chart.next,r.link.input.pointer,
    r.link.fixed.1.trans (congrArg Nat.cast (child_length (widen hd) C)),r.link.clean⟩

theorem library :
    Runs w prefixText s.mem k (changes f (base B q C f))
      (fun u => u = z.mem ∧ u 113 = (base B q C f:ℤ) ∧ u 146 = (base B q C f:ℤ) ∧
        u 150 = (C.length:ℤ) ∧ Guest.Clean (base B q C f) u) :=
  r.path.runs ⟨rfl,r.words⟩

theorem placed (site : Guest.Placed P s.pc (LayerTables.original s.pc)) :
    let E := changes f (base B q C f)
    let T := prefixPrice (h.context hd) t g ch s.pc
    run P k s = PMF.pure z ∧ z.pc = s.pc+760 ∧ z.halted = false ∧
    Guest.Placed P z.pc (ForestSwitch.program true z.pc) ∧
    WritePrefix P s k E ∧ z.time ≤ s.time+T ∧
    (∀ i ≤ k, ∀ u ∈ (run P i s).support, u.halted = false ∧
      SameOutside E s.mem u.mem ∧ u.mem 148 = s.mem 148 ∧
      (∀ j, 257 ≤ j → j < f → u.mem j = s.mem j) ∧
      u.time ≤ s.time+T ∧ u.peak ≤ max s.peak (space s.mem) + 2*T) ∧
    ∀ j, run P (k+j) s = run P j z := by
  intro E T
  unfold LayerTables.original at site
  have first := Compile.placed_left site
  have tail := Compile.placed_right site
  rw [LayerTables.prefix_length, ← r.pc] at tail
  obtain ⟨law,localRun⟩ := r.host P first
  have stores := r.path.writes P s rfl h.live (by rw [prefix_image]; exact first)
  refine ⟨law,r.pc,localRun.live,tail,stores,localRun.time,?_,?_⟩
  · intro i hi u hu
    have fr := stores.frame i hi u hu
    have time : u.time ≤ s.time + T := by
      obtain ⟨v,hv⟩ := (run P (k-i) u).support_nonempty
      have reach : v ∈ (run P k s).support := by
        rw [← Nat.add_sub_of_le hi,run_add,PMF.mem_support_bind_iff]
        exact ⟨u,hu,hv⟩
      rw [law,PMF.mem_support_pure_iff] at reach
      subst v
      exact (FasterSVP.RAM.run_mono P _ _ _ hv).1.trans localRun.time
    have growth := TapeRAM.run_growth hu
    have bound : TapeRAM.baseline u ≤ TapeRAM.baseline s + 2*T := by omega
    have high := h.high
    refine ⟨MatVec.live_prefix law localRun.live hi hu,fr,fr _ ?_,?_,time,
      (le_max_left ..).trans bound⟩
    · simp [changes]
      omega
    · intro j lo lt
      apply fr
      simp [changes]
      omega
  · intro j
    rw [run_add,law,PMF.pure_bind]

end Prefix

#print axioms prefix_uniform
#print axioms Prefix.library
#print axioms Prefix.placed
end CVPRelease.OriginalCast
