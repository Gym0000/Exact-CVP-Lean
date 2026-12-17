import ExactCVP.ReleaseDenomRAMWidths

/-!
# Exact footprints, including zero iterations

The empty call initializes the counter, constant and result, then takes
two loop exits. Neither address temporary is written. A nonempty call
visits every slot, including sparse zeros, and uses both temporaries.
-/

namespace CVPRelease.DenomRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At fragment SameOutside)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget WritePrefix)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun)

variable {P : Program} {x y : State} {W : Window} {m u : Memory}
  {s dst l w : ℕ} {q : Fin l → Pair}

variable {a k : ℕ} {es : List Effect}

def footprint (dst l : ℕ) : Finset ℕ :=
  if l = 0 then {20,21,220,256} else writes dst l

theorem footprint_card (high : 257 < dst) :
    (footprint dst l).card = if l = 0 then 4 else l+6 := by
  unfold footprint
  split
  · decide
  · exact writes_card high

/-- A write occurred in a supported live state, regardless of whether it
changed the previous word. -/
def Hit (P : Program) (x : State) (k a : ℕ) : Prop :=
  ∃ j < k, ∃ v ∈ (run P j x).support, v.halted = false ∧
    ∃ i, P[v.pc]? = some i ∧ writeTarget v.mem i = some a

theorem Records.pure_at (h : Records P x es) (hk : k ≤ es.length) :
    ∃ y, run P k x = PMF.pure y := by
  induction k with
  | zero => exact ⟨x, rfl⟩
  | succ k ih =>
    obtain ⟨v, hv⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨_, y, _, _, law, _⟩ := h k hk v (by rw [hv]; simp)
    exact ⟨y, by rw [run_add, hv, PMF.pure_bind, law]⟩

theorem Records.hit (h : Records P x es)
    (live : ∀ j < es.length, ∀ v ∈ (run P j x).support, v.halted = false) :
    Hit P x es.length a ↔ ∃ z, some (a,z) ∈ es := by
  constructor
  · rintro ⟨j, hj, v, hv, _, i, hi, hit⟩
    obtain ⟨op, _, fetch, target, _⟩ := h j hj v hv
    obtain rfl : op = i := Option.some.inj (fetch.symm.trans hi)
    rw [hit] at target
    have mem := List.getElem_mem hj
    cases eq : es[j] with
    | none => rw [eq] at target; contradiction
    | some p =>
      rcases p with ⟨addr, z⟩
      rw [eq] at target mem
      have : a = addr := Option.some.inj target
      exact ⟨z, this.symm ▸ mem⟩
  · rintro ⟨z, hz⟩
    obtain ⟨j, hj, val⟩ := List.mem_iff_getElem.mp hz
    obtain ⟨v, law⟩ := h.pure_at hj.le
    have hv : v ∈ (run P j x).support := by rw [law]; simp
    obtain ⟨i, _, fetch, target, _⟩ := h j hj v hv
    rw [val] at target
    exact ⟨j, hj, v, hv, live j hj v hv, i, fetch, target⟩

theorem footprint_in_journal (s : ℕ) (q : Fin l → Pair) (ha : a ∈ footprint dst l) :
    ∃ z, some (a,z) ∈ journal s dst q := by
  have init : a = 20 ∨ a = 21 ∨ a = 220 ∨ a = 256 ∨
      (0 < l ∧ (a = 22 ∨ a = 23)) ∨ a ∈ rg dst l := by
    rw [footprint] at ha
    split at ha
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      omega
    · rw [mem_writes] at ha
      rw [mem_rg]
      omega
  have first {e : Effect} (h : e ∈ firstEffects s q) : e ∈ journal s dst q :=
    List.mem_append_left _ h
  have body (i : Fin l) {e : Effect} (h : e ∈ scaleEffects s dst q i) :
      e ∈ journal s dst q :=
    List.mem_append_right _ (List.mem_append_right _
      (mem_loopEffects.mpr (.inr (.inr ⟨i,i.isLt,h⟩))))
  rcases init with rfl | rfl | rfl | rfl | ⟨pos, h⟩ | out
  · exact ⟨1, first (by simp [firstEffects])⟩
  · exact ⟨l, first (by simp [firstEffects])⟩
  · exact ⟨1, first (by simp [firstEffects])⟩
  · exact ⟨1, first (List.mem_append_right _ (mem_loopEffects.mpr (.inr (.inl rfl))))⟩
  · let i : Fin l := ⟨0,pos⟩
    rcases h with rfl | rfl
    · exact ⟨(q i).num, body i (by simp [scaleEffects])⟩
    · exact ⟨(q i).den, body i (by simp [scaleEffects])⟩
  · rw [mem_rg] at out
    let i : Fin l := ⟨a-dst, by omega⟩
    have eq : dst+i.val = a := Nat.add_sub_of_le out.1
    exact ⟨scaled q i, body i (by simp [scaleEffects, eq])⟩

/-- Exact equivalence for actual write targets in every embedding. -/
theorem hits_iff (lay : Layout W s dst l) (input : Ready s dst q x.mem)
    (live : x.halted = false) (here : At P x.pc (code x.pc)) (a : ℕ) :
    Hit P x (ticks l) a ↔ a ∈ footprint dst l := by
  let V := window W.hi (payload q)
  have lay' : Layout V s dst l := ⟨lay.srcLow, lay.dstLow, lay.srcEnd, lay.dstEnd, lay.sep⟩
  obtain ⟨_, placed⟩ := placed_of_payload lay' input
    (by simp only [V, window, Window.env]; omega) live here
  have path := writes_recorded lay.srcLow lay.dstLow lay.sep input P x rfl live here
  have obs := path.hit (a := a) (fun _ hj _ hv =>
    placed.live_at (by rw [journal_length] at hj; exact hj.le) hv)
  rw [journal_length] at obs
  refine ⟨fun hit => ?_, fun ha => obs.mpr (footprint_in_journal s q ha)⟩
  rw [footprint]
  split
  · rename_i empty
    subst l
    obtain ⟨z, hz⟩ := obs.mp hit
    simp [journal, firstEffects, secondEffects, loopEffects] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · obtain ⟨j, hj, v, hv, running, i, hi, target⟩ := hit
    exact placed.targets j hj v hv running i hi a target

theorem prefix_exact (lay : Layout W s dst l) (input : Ready s dst q m) :
    PrefixIn denomText m (ticks l) (footprint dst l) := by
  rintro P x rfl live here j hj v hv running i hi a hit
  exact (hits_iff lay input live here a).mp ⟨j, hj, v, hv, running, i, hi, hit⟩

theorem kernel_exact (lay : Layout W s dst l) (input : Ready s dst q m)
    (wide : payload q ≤ (W.env 0).width) :
    ∃ u, ExactRun W denomText m u (ticks l) (footprint dst l) ∧ Written s dst q u := by
  obtain ⟨u, path, out⟩ := denom_exact lay input wide
  have pre := prefix_exact lay input
  let v := LinftySVP.Algorithm.init m
  obtain ⟨z, hm, _, _, hosts⟩ := path.steps v rfl
  have here : At (code v.pc) v.pc (code v.pc) := At.self _
  have law := (hosts _ rfl here _ le_rfl).run
  have fr := (pre _ v rfl rfl here).frame _ le_rfl z (by rw [law]; simp)
  exact ⟨u, ⟨path.steps, hm ▸ fr, pre⟩, out⟩

/-- The tight footprint is also available in the standard composition API. -/
theorem kernel_run (lay : Layout W s dst l) (input : Ready s dst q m)
    (fit : Fits w q) (width : l*w ≤ W.width) :
    Runs W denomText m (ticks l) (footprint dst l) (Written s dst q) := by
  obtain ⟨_, path, out⟩ := kernel_exact lay input (fits_env fit width)
  exact path.runs out

#print axioms footprint
#print axioms hits_iff
#print axioms prefix_exact
#print axioms kernel_exact
#print axioms kernel_run

end CVPRelease.DenomRAM
