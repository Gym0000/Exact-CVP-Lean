import ExactCVP.ReleaseCorrectionWidths

/-! # Same-run resource bounds for both public entry points -/

namespace CVPRelease.Correction

open LinftySVP.Algorithm (Program State Memory run bits instructionCost deterministicState)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Layered (AtSteps memoryAddresses operands)
open CVPBase.Distance.Rows (Layout)
open CVP.ResidentPack (coeffWidth)

variable {m n base cp up cap g v A k j cells W e off N : ℕ}
    {P : Program} {s z y : State} {l : Layout} {load : Bool}
    {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ} {c : Fin n → ℤ}
    {us : List (Fin n → ℤ)}

theorem Access.mono {u : Memory} {i : LinftySVP.Algorithm.Instr} {D R : ℕ}
    (h : Access cells W u i) (hc : cells ≤ D) (hw : W ≤ R) : Access D R u i :=
  ⟨fun a ha => (h.1 a ha).trans_le hc, fun x hx => (h.2 x hx).trans hw⟩

theorem prefix_of_access (h : AtSteps P k s (Access cells W)) : PrefixBounds P s k cells W :=
  fun a ha u hu live i get => (h a ha u hu live i get).bounds

theorem append_access (law : run P k s = PMF.pure y)
    (first : AtSteps P k s (Access cells W)) (last : AtSteps P j y (Access cells W)) :
    AtSteps P (k+j) s (Access cells W) := by
  intro a ha u hu
  by_cases early : a < k
  · exact first a early u hu
  rw [show a = k+(a-k) by omega, Input.continue_run law] at hu
  exact last _ (by omega) u hu

/-- A short block's total payment bounds all of its actual operands,
including the word behind a load pointer. -/
theorem paid_access {D : ℕ} (law : run P k s = PMF.pure z)
    (bounds : PrefixBounds P s k cells D) (pay : z.time ≤ s.time + W) :
    AtSteps P k s (Access cells W) := by
  intro a ha u hu live i fetch
  have h := bounds a ha u hu live i fetch
  constructor
  · cases i <;> simp [memoryAddresses, LinftySVP.WordRAM.Compiler.InstructionBounds] at h ⊢ <;> tauto
  by_cases stop : i = .halt
  · simp [stop, operands]
  by_cases coin : ∃ d, i = .randBit d
  · obtain ⟨d, rfl⟩ := coin; simp [operands]
  let w := deterministicState u i
  have step : w ∈ (run P (a+1) s).support := by
    rw [LinftySVP.Algorithm.run_add]
    refine (PMF.mem_support_bind_iff ..).mpr ⟨u, hu, ?_⟩
    rw [LinftySVP.Algorithm.run_one,
      LinftySVP.Algorithm.step_deterministic P u i live fetch stop (not_exists.mp coin)]
    simp [w]
  obtain ⟨r, hr, rest⟩ := LinftySVP.Algorithm.run_support_extend P s w ha step
  rw [law, PMF.mem_support_pure_iff] at hr
  subst r
  have after := (FasterSVP.RAM.run_mono P _ w z rest).1
  change u.time + instructionCost u.mem i ≤ z.time at after
  have before := (FasterSVP.RAM.run_mono P _ s u hu).1
  exact operands_le (by omega)

theorem Returned.bounds (r : Returned P s B t c us l base cp up cap k z)
    (h : Ready B t c us l base cp up s.mem)
    (words : Words B t g) (coeff : coeffWidth c us ≤ v)
    (addr : addressLength e m n (count us) l cp up ≤ A) (pos : s.pc ≤ e+8) :
    let R := price (width m n cap g v A)
    k ≤ scans m n (count us) cap ∧ z.time ≤ s.time + k*R ∧
      AtSteps P k s (Access (extent m n (count us) l cp up) R) := by
  have bound := rate_le (cap := cap) h words coeff addr pos
  exact ⟨r.duration.trans_eq (steps_eq ..),
    r.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left k bound) _),
    fun a ha u hu live i get => (r.access a ha u hu live i get).mono le_rfl bound⟩

theorem Leg.bounds (r : Leg P s load base N cap cp off k z)
    (addr : addressLength e m n N l cp up ≤ A) (pos : s.pc+4 ≤ e+132) (g v : ℕ) :
    let R := price (width m n cap g v A)
    z.time ≤ s.time + k*R ∧ AtSteps P k s (Access (extent m n N l cp up) (4*R)) := by
  intro R
  have sm : (max cp (s.pc+4)).size ≤ A := by
    apply le_trans (Nat.size_le_size _) addr
    unfold extent
    omega
  have unit : (window cp cap).unit (s.pc+4) ≤ R := by
    change 1 + 3*(max cp (s.pc+4)).size + (cap.size + (max cp (s.pc+4)).size + 2 + 1)^2 ≤ _
    have le : cap.size + (max cp (s.pc+4)).size + 2 ≤ width m n cap g v A := by
      unfold width
      omega
    have sq := Nat.pow_le_pow_left (Nat.add_le_add_right le 1) 2
    unfold R price
    omega
  have pay := r.span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_right k unit) _)
  rw [Nat.mul_comm R k] at pay
  refine ⟨pay, paid_access (D := ((window cp cap).env (s.pc+4)).width) r.span.run ?_
    (pay.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ r.ticks) _))⟩
  exact r.span.prefix.mono (by change cp ≤ _; unfold extent; omega) le_rfl

/-- Duration, elapsed time and effective addresses are for the same
execution as the result tag. No bound on old scratch values is used. -/
theorem Called.bounds (r : Called P s B t c us l base cp up cap k z)
    (ready : Ready B t c us l base cp up s.mem)
    (words : Words B t g) (coeff : coeffWidth c us ≤ v)
    (addr : addressLength s.pc m n (count us) l cp up ≤ A) :
    let R := price (width m n cap g v A)
    k ≤ scans m n (count us) cap + 12 ∧ z.time ≤ s.time + k*R ∧
    z.time ≤ s.time + timeBound m n (count us) cap g v A ∧
    AtSteps P k s (Access (extent m n (count us) l cp up) (4*R)) := by
  intro R
  have dur := r.duration
  rw [steps_eq] at dur
  obtain ⟨a, u, b, x, d, w, f, rfl, head, fill, body, tail⟩ := r
  have priceBody := rate_le (cap := cap) ready words coeff addr (pc := x.pc)
    (by rw [fill.pc, head.pc])
  obtain ⟨p, hp⟩ := head.bounds addr (by omega) g v
  obtain ⟨q, hq⟩ := fill.bounds addr (by rw [head.pc]; omega) g v
  obtain ⟨t', ht⟩ := tail.bounds addr (by rw [body.pc, fill.pc, head.pc]) g v
  have pay := body.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left d priceBody) _)
  have full : z.time ≤ s.time + (a+b+d+f)*R := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
    unfold R
    omega
  refine ⟨dur, full, full.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ dur) _), ?_⟩
  rw [Nat.add_assoc, Nat.add_assoc]
  refine append_access head.span.run hp (append_access fill.span.run hq
    (append_access body.law ?_ ht))
  exact fun i hi y hy live op get => (body.access i hi y hy live op get).mono le_rfl
    (priceBody.trans (Nat.le_mul_of_pos_left _ (by decide)))

end CVPRelease.Correction
#print axioms CVPRelease.Correction.Returned.bounds
#print axioms CVPRelease.Correction.Called.bounds
