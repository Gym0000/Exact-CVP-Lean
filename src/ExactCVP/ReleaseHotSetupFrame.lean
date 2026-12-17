import ExactCVP.ReleaseHotSetupLayout

/-!
# Keeping the controller registers live

The generic scalar ABI reserves all of 20 through 199. Inspect the actual
relocated arithmetic instructions instead. Separate that store-free fragment
from the four indirect stores, whose addresses follow from the row cursors.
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

open LinftySVP.Algorithm (Instr)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget)
open WarmTargets

def trim (E : Finset ℕ) : Finset ℕ := E.filter (fun i => i < 44 ∨ 200 ≤ i)

theorem trim_sub (E : Finset ℕ) : trim E ⊆ E := Finset.filter_subset ..

theorem trim_mono {E D : Finset ℕ} (h : E ⊆ D) : trim E ⊆ trim D := by
  intro i hi
  obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨h a,b⟩

/-- This check rejects all indirect stores, even those with a low pointer register. -/
def direct : Instr → Bool
  | .const d _ | .add d _ _ | .sub d _ _ | .mul d _ _ | .ediv d _ _ | .emod d _ _
  | .load d _ | .randBit d => decide (d < 44 ∨ 200 ≤ d)
  | .store .. => false
  | .jmpPos .. | .halt => true

theorem direct_ok {a : ℕ} {s : Memory} {i : Instr} (ok : direct i = true)
    (hit : writeTarget s i = some a) : a < 44 ∨ 200 ≤ a := by
  cases i <;> simp_all [direct, writeTarget]

theorem compute_direct (pc : ℕ) : (image compute pc).all direct = true := rfl

variable {W : Window} {s u : Memory} {E : Finset ℕ} {c : Text} {k n b l r : ℕ}

/-- Locality follows from returning live in every enclosing program. Thus
the static instruction check is valid also for arbitrary host prefixes. -/
theorem restrict_direct (path : ExactRun W c s u k E)
    (ok : ∀ pc, (image c pc).all direct = true) :
    ExactRun W c s u k (trim E) := by
  have pre : PrefixIn c s k (trim E) := by
    intro P x hm live here j hj v hv on i fetch a hit
    have inside : i ∈ image c x.pc := by
      refine Pilot.B.draw_local_fetch here ?_ hj hv fetch
      intro Q atQ z hz
      obtain ⟨y, _, _, alive, spans⟩ := path.steps x hm
      rw [(spans Q live atQ _ le_rfl).run, PMF.mem_support_pure_iff] at hz
      exact hz.symm ▸ alive live
    exact Finset.mem_filter.mpr ⟨path.writes P x hm live here j hj v hv on i fetch a hit,
      direct_ok (List.all_eq_true.mp (ok x.pc) i inside) hit⟩
  let x : State := ⟨0, s, false, 0, 0⟩
  let Q := image c 0
  obtain ⟨z, eq, _, _, spans⟩ := path.steps x rfl
  have mem : z ∈ (run Q k x).support := by
    rw [(spans Q rfl (At.self Q) _ le_rfl).run]; simp
  exact ⟨path.steps, eq ▸ (pre Q x rfl rfl (At.self Q)).frame k le_rfl z mem, pre⟩

/-- Both pairs are committed while the caller's scalar bank above 43 is frozen. -/
theorem commit {q v : ℚ} (ll : 257 < l) (lr : 257 < r)
    (hl : l+2 ≤ W.hi) (hr : r+2 ≤ W.hi) (sep : apart l 2 r 2)
    (hk : k+1 ≤ W.hi) (wide : width n b ≤ W.width)
    (pl : s 204 = (l : ℤ)) (pr : s 205 = (r : ℤ))
    (count : s 207 = ((k+1 : ℕ) : ℤ)) (ready : Ready q v n b s) :
    ∃ z, ExactRun W commitRow s z 10 (trim (writes l r 1)) ∧
      PairAt z l q ∧ PairAt z r v ∧ z 202 = s 202 ∧ z 203 = s 203 ∧
      z 204 = ((l+2 : ℕ) : ℤ) ∧ z 205 = ((r+2 : ℕ) : ℤ) ∧ z 207 = (k : ℤ) := by
  obtain ⟨a, left, first, next, one⟩ :=
    putFirst_trace ll hl pl ready.left (fits_mono ready.leftBits (in_env wide))
  have keep (i : ℕ) (h : 200 ≤ i ∧ i < 256 ∧ i ≠ 204) : a i = s i :=
    left.frame _ (by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg]
      omega)
  have old := ready.right.keep (z := a) fun _ _ _ => keep _ (by omega)
  have size : halfBits n b ≤ (W.env 0).width := le_trans (by unfold width; omega) (in_env wide)
  obtain ⟨z, right, second, endp, dec⟩ :=
    putSecond_trace lr hr hk ((keep _ (by decide)).trans pr) old
      (fits_mono ready.rightBits size) one ((keep _ (by decide)).trans count)
  have safe (i : ℕ) (h : 202 ≤ i ∧ i ≤ 204 ∨ l ≤ i ∧ i < l+2) : z i = a i := by
    apply right.frame
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg]
    unfold apart at sep
    omega
  have head : ExactRun W (block putFirst) s a 5 ({25,204} ∪ rg l 2) :=
    ⟨left.steps, left.frame, left.writes⟩
  have tail : ExactRun W (block putSecond) a z 5 ({205,207} ∪ rg r 2) :=
    ⟨right.steps, right.frame, right.writes⟩
  refine ⟨z, (head.enlarge ?_).seq (tail.enlarge ?_), first.keep (fun _ _ _ => safe _ (by omega)),
    second, (safe _ (.inl (by decide))).trans (keep _ (by decide)),
    (safe _ (.inl (by decide))).trans (keep _ (by decide)), (safe _ (.inl (by decide))).trans next, endp, dec⟩
  all_goals
    intro i hi
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg] at hi
    rw [trim, Finset.mem_filter, mem_writes, mem_scratch, mem_computing, mem_folding]
    omega

#print axioms compute_direct
#print axioms restrict_direct
#print axioms commit
end CVPRelease.HotSetup
