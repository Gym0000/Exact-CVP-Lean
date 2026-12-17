import ExactCVP.ReleaseCorrectionLayout

/-! # A live return on the public sparse RAM -/

namespace CVPRelease.Correction

open LinftySVP.Algorithm (Program State Memory run WellFormed space)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered (AtSteps)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open CVPBase.Distance.Rows (Layout)
open CVP.ResidentFuel (stepBound rateBound Return result)
open CVP.ResidentRound (point)
open CVP.FixedMoves (walk correct)
open CVP.ResidentPack (numeratorWidth coeffWidth matrix_bits target_bits coeff_bits)

variable {m n e base cp up cap k : ℕ} {l : Layout}
    {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ} {c : Fin n → ℤ}
    {us : List (Fin n → ℤ)} {s z : State} {P : Program}

/-- Price of an individual instruction at the indicated placement. -/
def rate (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
    (c : Fin n → ℤ) (us : List (Fin n → ℤ)) (e : ℕ) (l : Layout)
    (base cp up cap : ℕ) :=
  rateBound B t e l base cp up (count us) cap (numeratorWidth B t) (coeffWidth c us + 2*cap)

/-- The full observation before the next instruction is fetched. -/
structure Returned (P : Program) (s : State) (B : Matrix (Fin m) (Fin n) ℚ)
    (t : Fin m → ℚ) (c : Fin n → ℤ) (us : List (Fin n → ℤ)) (l : Layout)
    (base cp up cap k : ℕ) (z : State) : Prop where
  law : run P k s = PMF.pure z
  pc : z.pc = s.pc+120
  live : z.halted = false
  output : Return B t c us l base cp up cap s.mem z.mem
  current : point n cp z.mem = walk B t us c cap
  writes : WritePrefix P s k (Finset.range (cp+n))
  duration : k ≤ stepBound m n (count us) cap
  time : z.time ≤ s.time + k * rate B t c us s.pc l base cp up cap
  well : WellFormed z
  peak : z.peak ≤ max s.peak (space s.mem) + 2*(z.time-s.time)
  access : AtSteps P k s (Access (extent m n (count us) l cp up) (rate B t c us s.pc l base cp up cap))
  inside : ∀ j < k, ∀ v ∈ (run P j s).support, s.pc ≤ v.pc ∧ v.pc < s.pc+120 ∧ v.halted = false

private theorem path (h : Ready B t c us l base cp up s.mem)
    (fuel : s.mem (base+count us+8) = ↑cap) :
    ∃ r k, k ≤ stepBound m n (count us) cap ∧
      CVPBase.RAM.Path (Pilot.Relay.lower (image s.pc)) (cp+n)
        (rate B t c us s.pc l base cp up cap) s.pc s.mem (s.pc+120) r k ∧
      Return B t c us l base cp up cap s.mem r :=
  CVP.ResidentFuel.loop B t c us (placed (image_at s.pc)) h.input h.room fuel le_rfl
    (matrix_bits B t) (target_bits B t) (coeff_bits c us c List.mem_cons_self)
    (fun u hu => coeff_bits c us u (List.mem_cons_of_mem _ hu))

/-- Choose the exact duration and all five fields of the return state
before choosing a host. No initial bound on either clock is needed. -/
theorem uniform (live : s.halted = false) (h : Ready B t c us l base cp up s.mem)
    (fuel : s.mem (base+count us+8) = ↑cap) :
    ∃ k z, ∀ P, At P s.pc (code s.pc) → Returned P s B t c us l base cp up cap k z := by
  obtain ⟨u, k, dur, p, out⟩ := path h fuel
  obtain ⟨z, law, pc, data, running, time⟩ := Input.path_run_old p (s := s) rfl rfl live
  have tr := path_trace p (s := s) rfl rfl live
  have wr := Input.path_writes p (s := s) rfl rfl live
  have current : point n cp z.mem = walk B t us c cap := by
    obtain ⟨_, _, _, alt, eq⟩ := terminal (placed (image_at s.pc)) h fuel
    obtain ⟨v, law', pc', data', _⟩ := Input.path_run_old alt (s := s) rfl rfl live
    have same := (tr.unique (path_trace alt rfl rfl live) law law' pc pc').2
    rw [same, data', eq]
  have pos : 0 < k := by
    by_contra! bad
    have zero : k = 0 := by omega
    rw [zero] at law
    change PMF.pure s = PMF.pure z at law
    rw [← pure_eq law] at pc
    omega
  obtain ⟨v, i, first, _, get, nh, nr, _⟩ := tr 0 pos
  have eq : s = v := pure_eq first
  subst v
  obtain ⟨well, peak⟩ := peak_of_first law pos live get nh nr
  have lo := h.low
  have hi := h.high
  have room := h.room
  refine ⟨k, z, fun Q place =>
    ⟨(tr.link place le_rfl).trans law, pc, running, data.symm ▸ out, current,
      Input.path_writes (rehost p place) rfl rfl live, dur, time, well, peak, ?_, ?_⟩⟩
  · apply access_of_variants tr wr (by unfold extent; omega) (by unfold extent; omega) _ place
    intro a high d
    let v : State := {s with mem := s.mem.update a d}
    have cell : v.mem (base+count us+8) = ↑cap := by
      have ne : base+count us+8 ≠ a := by unfold extent at high; omega
      simp [v, Finsupp.update_apply, ne, fuel]
    obtain ⟨_, _, _, alt, _⟩ := path (s := v) (h.tail high d) cell
    obtain ⟨r, law', pc', _⟩ := Input.path_run_old alt (s := v) rfl rfl live
    exact ⟨_, r, path_trace alt rfl rfl live, law', pc', Input.path_writes alt rfl rfl live⟩
  · intro j hj v hv
    obtain ⟨w, op, law', hv', f, nh', _⟩ := tr j hj
    rw [tr.link place hj.le, law', PMF.mem_support_pure_iff] at hv
    subst v
    have found := image_fetch f nh'
    exact ⟨found.1, found.2.1, hv'⟩

theorem placed_run (place : At P s.pc (code s.pc)) (live : s.halted = false)
    (h : Ready B t c us l base cp up s.mem) (fuel : s.mem (base+count us+8) = ↑cap) :
    ∃ k z, Returned P s B t c us l base cp up cap k z := by
  obtain ⟨k, z, all⟩ := uniform live h fuel
  exact ⟨k, z, all P place⟩

namespace Returned

variable (r : Returned P s B t c us l base cp up cap k z)
include r

theorem resume (j : ℕ) : run P (k+j) s = run P j z := Input.continue_run r.law j

theorem frame : SameOutside (Finset.range (cp+n)) s.mem z.mem :=
  r.writes.frame k le_rfl z (by rw [r.law]; simp)

theorem prefix_bounds : PrefixBounds P s k (extent m n (count us) l cp up)
    (rate B t c us s.pc l base cp up cap) :=
  fun j hj v hv live i get => (r.access j hj v hv live i get).bounds

theorem descriptor (i : ℕ) (hi : i ≤ 7) :
    z.mem (base+count us+i) = s.mem (base+count us+i) :=
  r.output.gap (base+(0::us).length+i) (Nat.le_add_right ..) (by have := r.output.next.room; omega) (by omega)

theorem accepted (x : Fin n → ℤ) :
    (correct B t us cap c).1 = some x ↔ z.mem 3 = 0 ∧ point n cp z.mem = x := by
  rw [← r.output.outcome, result]
  split <;> simp_all

theorem exhausted :
    z.mem 3 = -1 ↔ (correct B t us cap c).1 = none := by
  rw [← r.output.outcome, result]
  rcases r.output.tag with h | h <;> simp [h]

theorem failure (fail : (correct B t us cap c).1 = none) :
    z.mem 3 = -1 ∧ z.mem (base+count us+8) = 0 ∧ result n cp z.mem = none := by
  refine ⟨r.exhausted.mpr fail, ?_, r.output.outcome.trans fail⟩
  obtain ⟨j, _, _, status⟩ := CVP.FixedMoves.correct_spec B t us c cap
  rcases status with ⟨_, eq⟩ | ⟨_, _, eq⟩
  · exact r.output.remaining.trans (by simp [eq])
  · simp [eq] at fail

end Returned
end CVPRelease.Correction

#print axioms CVPRelease.Correction.uniform
#print axioms CVPRelease.Correction.placed_run
#print axioms CVPRelease.Correction.Returned.failure
