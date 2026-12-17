import ExactCVP.ReleaseSafeStartStore

/-!
# The exact clock of every high write

After the raw loader, each full group of six instructions has just one
store, at offset one. Before and after those groups there are no writes
to the destination interval. This also rules out transient writes that are
later undone.
-/

namespace CVPRelease.SafeStart

open LinftySVP.Algorithm (Program State Memory Instr bits addressBits run loadBits init execute
  WellFormed space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib (WordsAt PrefixIn rg)
open RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule)
open Spec (Basis cvpBits)

variable {m n k j i e p : ℕ} {P : Program} {s u v z : State} {B : Basis m n}
  {t : Fin m → ℚ} {c : Schedule} {yes no : Text} {xs : List Bool}

private def straight : Instr → Bool
  | .const .. | .load .. | .store .. | .add .. | .sub .. => true
  | _ => false

private theorem next_pc {op : Instr} (live : u.halted = false)
    (fetch : P[u.pc]? = some op) (ok : straight op = true)
    (hv : v ∈ (LinftySVP.Algorithm.step P u).support) : v.pc = u.pc + 1 := by
  have law := LinftySVP.Algorithm.step_deterministic P u op live fetch
    (by rintro rfl; contradiction) (by rintro _ rfl; contradiction)
  rw [law, PMF.mem_support_pure_iff] at hv
  subst v
  cases op <;> first | rfl | contradiction

private theorem pc_five (place : At P 88 (moveCode 88)) (offset : e = 88 ∨ e = 93)
    (d : ℕ) (hd : d < 5) : ∃ op, P[e+d]? = some op ∧ straight op = true := by
  have inside : e-88+d < (moveCode 88).length := by rw [move_length]; omega
  have fetch := place _ inside
  rw [show 88+(e-88+d) = e+d by omega, List.getElem?_eq_getElem inside] at fetch
  refine ⟨_, fetch, ?_⟩
  rcases offset with rfl | rfl <;> interval_cases d <;> rfl

private theorem only_store (place : At P 88 (moveCode 88)) (pc : 88 ≤ u.pc ∧ u.pc < 99)
    (high : 258 ≤ p) {op : Instr} (fetch : P[u.pc]? = some op)
    (hit : writeTarget u.mem op = some p) : u.pc = 94 := by
  let d := u.pc-88
  have hd : d < 11 := by unfold d; omega
  have eq : u.pc = 88+d := by unfold d; omega
  have code := place d hd
  rw [← eq, fetch] at code
  suffices d = 6 by omega
  generalize d = r at hd code ⊢
  interval_cases r <;> first | rfl | (
    simp [move_literal] at code
    subst op
    simp [writeTarget] at hit)
  all_goals omega

/-- A fetched instruction writes p at the stated fuel in the original host. -/
def WritesAt (P : Program) (xs : List Bool) (j p : ℕ) : Prop :=
  ∃ u ∈ (execute P xs j).support, u.halted = false ∧
    ∃ op, P[u.pc]? = some op ∧ writeTarget u.mem op = some p

namespace Public

variable (h : Public P z c B t yes no k)
include h

private theorem five (start : execute P (cvpBits B t) j = PMF.pure s)
    (pos : s.pc = e) (offset : e = 88 ∨ e = 93) (bound : i ≤ 5)
    (early : j+i ≤ k) (hv : v ∈ (execute P (cvpBits B t) (j+i)).support) :
    v.pc = e+i := by
  have place : At P 88 (moveCode 88) := h.place.right.left
  induction i generalizing v with
  | zero =>
    rw [Nat.add_zero, start, PMF.mem_support_pure_iff] at hv
    exact hv ▸ pos
  | succ i ih =>
    change v ∈ (run P (j+i+1) (init (loadBits (cvpBits B t)))).support at hv
    rw [LinftySVP.Algorithm.run_add] at hv
    obtain ⟨u, hu, last⟩ := (PMF.mem_support_bind_iff _ _ _).mp hv
    rw [LinftySVP.Algorithm.run_one] at last
    have prev := ih (by omega) (by omega) hu
    obtain ⟨op, fetch, ok⟩ := pc_five place offset i (by omega)
    rw [← prev] at fetch
    have live := (h.prefix_mono (by omega) hu).1
    exact (next_pc live fetch ok last).trans (by rw [prev, Nat.add_assoc])

private theorem high_time (high : a (cvpBits B t).length ≤ p) (early : i < k)
    (hw : WritesAt P (cvpBits B t) i p) :
    ∃ r : Fin (Input.fields B t).length,
      i = storeTick (cvpBits B t).length (Input.fieldCount m n) r.val ∧
      p = a (cvpBits B t).length + r.val := by
  obtain ⟨u, hu, live, op, fetch, hit⟩ := hw
  obtain ⟨j, x, y, clock, path⟩ := h.stages
  have place : At P 88 (moveCode 88) := h.place.right.left
  have far := (beyond (cvpBits B t).length).1.trans high
  have lo : j ≤ i := by
    by_contra! lt
    have small := Finset.mem_range.mp (path.loader.writes i lt u hu live op fetch p hit)
    have := (beyond (cvpBits B t).length).2
    omega
  have endLoop : i < j + moveTicks (Input.fields B t).length := by
    by_contra! late
    let endCopy := j + moveTicks (Input.fields B t).length
    have go : run P endCopy (init (loadBits (cvpBits B t))) = PMF.pure y :=
      (path.loader.resume _).trans path.move.span.run
    have hv : u ∈ (run P (i-endCopy) y).support := by
      change u ∈ (run P i (init (loadBits (cvpBits B t)))).support at hu
      rw [show i = endCopy + (i-endCopy) by unfold endCopy; omega, Input.continue_run go] at hu
      exact hu
    have rem : i-endCopy < gateTicks c n := by unfold endCopy; unfold tailTicks at clock; omega
    have := gate_low (path.dispatch.writes _ rem u hv live op fetch _ hit)
    omega
  have first : j+5 ≤ i := by
    by_contra! before
    have atPC := h.five (i := i-j) (v := u) path.loader.law (e := 88) path.loader.pc
      (.inl rfl) (by omega) (by omega) (by rwa [Nat.add_sub_of_le lo])
    have := only_store place (by omega) far fetch hit
    omega
  let r := (i-(j+5))/6
  let d := (i-(j+5))%6
  have index : r < (Input.fields B t).length := by
    unfold moveTicks at endLoop
    unfold r
    omega
  have delay : d ≤ 5 := by unfold d; omega
  have idx : j+moveTicks r + d = i := by unfold r d moveTicks; omega
  have start : j = loaderTicks (cvpBits B t).length (Input.fieldCount m n) := by
    rw [path.clock, Input.fields_length]
  obtain ⟨_, a₁, _, base, _, pc, _⟩ := h.breakpoint index.le
  rw [ite_eq_left index] at pc
  rw [← start] at base
  have atPC := h.five (i := d) (v := u) base pc (.inr rfl) delay (by omega) (by rwa [idx])
  have whereAt := only_store place (by omega) far fetch hit
  have eq : i = storeTick (cvpBits B t).length (Input.fieldCount m n) r := by
    unfold storeTick
    omega
  let idxFin : Fin (Input.fields B t).length := ⟨r, index⟩
  obtain ⟨_, x', _, _, _, _, _, _, law, _, store, _⟩ := h.store_at idxFin
  rw [eq, law, PMF.mem_support_pure_iff] at hu
  subst u
  rw [store.fetch, Option.some.injEq] at fetch
  subst op
  exact ⟨idxFin, eq, Option.some.inj (hit.symm.trans store.actual)⟩

/-- Each high destination is written exactly once. No other high location
is written at all. This characterization includes the first free cell. -/
theorem high_write_iff (high : a (cvpBits B t).length ≤ p) :
    let L := (cvpBits B t).length
    (i < k ∧ WritesAt P (cvpBits B t) i p) ↔
      p < free L m n ∧ i = storeTick L (Input.fieldCount m n) (p-a L) := by
  intro L
  have base : a L ≤ p := high
  constructor
  · rintro ⟨early, hw⟩
    obtain ⟨r, clock, pos⟩ := h.high_time high early hw
    have hi : r.val < Input.fieldCount m n := r.isLt.trans_eq (Input.fields_length B t)
    unfold free F₀ L
    exact ⟨by omega, by rw [pos, Nat.add_sub_cancel_left]; exact clock⟩
  · rintro ⟨bound, clock⟩
    have index : p-a L < (Input.fields B t).length := by
      rw [Input.fields_length]
      unfold free F₀ at bound
      omega
    let r : Fin (Input.fields B t).length := ⟨p-a L, index⟩
    obtain ⟨_, u, _, _, _, _, _, _, law, _, store, _, _, early⟩ := h.store_at r
    have target : a (cvpBits B t).length + r.val = p := Nat.add_sub_of_le high
    rw [clock]
    refine ⟨early, u, ?_, store.before, _, store.fetch, ?_⟩
    · rw [law]; simp
    · exact store.actual.trans (congrArg some target)

end Public
end CVPRelease.SafeStart

#print axioms CVPRelease.SafeStart.Public.high_write_iff
