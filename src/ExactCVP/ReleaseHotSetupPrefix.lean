import ExactCVP.ReleaseHotSetupStage

/-!
# Safety at the stopping time of each sample

All paths share the prefix through the physical draw. After that breakpoint
prefixes are indexed by the actual tape. This avoids including instructions
of the caller after a shorter execution has returned.
-/
namespace CVPRelease.HotSetup

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open ActualTags (queries bitLift)
open TapeRAM (Tape image)
open Edge (ExactRun)

open LinftySVP.Algorithm (run_add space)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open TapeRAM (tapeOut tapeTicks)

variable {P : Program} {x a z : State} {p F m n b : ℕ} {B : Basis m n} {t : Fin m → ℚ}
    {c : Bool} {y : Tape n → State} {j : Tape n → ℕ}

def cut (n : ℕ) := 33 + tapeTicks n

/-- A state during the common prefix or during one of the actual continuations. -/
def During (c : Bool) (P : Program) (x a : State) (m : ℕ) (j : Tape n → ℕ) (z : State) :=
  (∃ k ≤ cut n, z ∈ (run P k x).support) ∨
    ∃ w, ∃ k ≤ elapsed c m n (j w), z ∈ (run P k (tapeOut a w)).support

structure Safe (c : Bool) (p F b : ℕ) (B : Basis m n) (t : Fin m → ℚ) (x z : State) : Prop where
  live : z.halted = false
  kept : Preserved c p F B t x.mem z.mem
  clock : z.time ≤ x.time + price c F m n b x.pc
  peak : z.peak ≤ TapeRAM.baseline x + 2*price c F m n b x.pc
  space : space z.mem ≤ TapeRAM.baseline x + 2*price c F m n b x.pc
  words : ∀ i, z.mem i = x.mem i ∨ bits (z.mem i) ≤ price c F m n b x.pc

namespace Trace
variable (h : Trace c P x p F b B t a y j)
include h

theorem front : TapeRAM.Call (window F m n b) P x (cut n) (33+15)
    (scratch ∪ TapeRAM.tapeWrites F n) (TapeRAM.tapeLaw n) (tapeOut a) := by
  have limit : x.pc+(lowered head).size ≤ P.length := by
    have existsEnd : ∃ i, P[a.pc]? = some i := by
      have pos : 0 < tapeTicks n := by rw [TapeRAM.tape_ticks]; omega
      by_contra! lost
      have no : P[a.pc]? = none := by
        cases eq : P[a.pc]? with
        | none => rfl
        | some i => exact False.elim (lost i eq)
      obtain ⟨u, hu⟩ := (run P 1 a).support_nonempty
      have live := (h.draw.call.prefix_safe pos hu).1
      simp only [LinftySVP.Algorithm.run_one, LinftySVP.Algorithm.step, FasterSVP.RAM.step,
        h.start.live, Bool.false_eq_true, ite_false, no, PMF.mem_support_pure_iff] at hu
      subst u
      cases live
    obtain ⟨_, fetch⟩ := existsEnd
    rw [head_size, ← h.start.next]
    exact (List.getElem?_eq_some_iff.mp fetch).choose.le
  exact h.draw.call.prepend (h.start.span P.length limit) h.start.next h.start.targets

theorem prefix_bound (hz : During c P x a m j z) :
    z.halted = false ∧ SameOutside (writes c F m n) x.mem z.mem ∧
    (∃ k, z ∈ (run P k x).support) ∧ ∃ w, z.time ≤ (y w).time := by
  have start := h.front
  have sub : scratch ∪ TapeRAM.tapeWrites F n ⊆ writes c F m n :=
    Finset.union_subset scratch_sub tape_sub
  rcases hz with ⟨k,hk,hz⟩ | ⟨w,k,hk,hz⟩
  · obtain ⟨alive, fr, _⟩ := start.prefix_safe hk hz
    obtain ⟨w, _, endp⟩ := start.prefix_return hk hz
    have mem : y w ∈ (run P (elapsed c m n (j w)) (tapeOut a w)).support := by
      rw [(h.endAt w).deterministic]; simp
    exact ⟨alive, fr.mono sub, ⟨k, hz⟩, w, (QueryRAM.run_word endp 0).1.trans
      (QueryRAM.run_word mem 0).1⟩
  · have before := start.physical (TapeRAM.tapeLaw_mem w)
    have last := h.endAt w
    obtain ⟨alive, fr⟩ := last.caller k hk z hz
    obtain ⟨v, later⟩ := (run P (elapsed c m n (j w)-k) z).support_nonempty
    have endp : v ∈ (run P (elapsed c m n (j w)) (tapeOut a w)).support := by
      rw [← Nat.add_sub_of_le hk, run_add]
      exact (PMF.mem_support_bind_iff ..).mpr ⟨z,hz,later⟩
    rw [last.deterministic, PMF.mem_support_pure_iff] at endp
    subst v
    exact ⟨alive, ((start.frame (TapeRAM.tapeLaw_mem w)).mono sub).trans fr,
      ⟨cut n+k, by rw [run_add]; exact (PMF.mem_support_bind_iff ..).mpr ⟨_,before,hz⟩⟩,
      w, (QueryRAM.run_word later 0).1⟩

theorem safe (e : Entry p F B t x.mem) (hz : During c P x a m j z) :
    Safe c p F b B t x z := by
  obtain ⟨alive, fr, ⟨_,mem⟩, w, le⟩ := h.prefix_bound hz
  have clock := le.trans (h.clock e.low w)
  have growth := TapeRAM.run_growth mem
  have cap : TapeRAM.baseline z ≤ TapeRAM.baseline x + 2*price c F m n b x.pc := by omega
  exact ⟨alive, preserve e fr, clock, (le_max_left ..).trans cap, (le_max_right ..).trans cap,
    fun i => (QueryRAM.run_word mem i).2.imp_right fun _ => by omega⟩

/-- A uniform write certificate for the joint text up to a duration common
to every possible tape, with an independent exact certificate for each suffix. -/
theorem common (k : ℕ) (le : ∀ w, k ≤ elapsed c m n (j w)) :
    WritePrefix P x (cut n+k) (writes c F m n) := by
  intro l hl v hv live i fetch d hit
  by_cases early : l < cut n
  · exact (Finset.union_subset scratch_sub tape_sub)
      (h.front.writes l early v hv live i fetch d hit)
  have eq : l = cut n + (l-cut n) := by omega
  rw [eq, run_add, h.front.law, PMF.bind_map] at hv
  obtain ⟨w, _, after⟩ := (PMF.mem_support_bind_iff ..).mp hv
  exact (h.endAt w).targets _ ((show l-cut n < k by omega).trans_le (le w)) v after live i fetch d hit

end Trace

theorem joint_prefix (e : Entry p F B t x.mem) (rank : c = true → LinearIndependent ℚ B.col) :
    PrefixIn (programText c) x.mem (duration c m n 0) (writes c F m n) := by
  intro P z hm live here
  have src : Entry p F B t z.mem := hm.symm ▸ e
  obtain ⟨_, _, _, path⟩ := trace src.source (WarmTargets.field_widths B t) rank live (P := P) here
  exact path.common (elapsed c m n 0) (fun _ => Nat.add_le_add_right (Nat.zero_le _) _)

#print axioms Trace.safe
#print axioms joint_prefix
end CVPRelease.HotSetup
