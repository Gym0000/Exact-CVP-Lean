import ExactCVP.ReleaseCompile
import ExactCVP.ReleaseHeap
import ExactCVP.ReleaseLog

/-! # Assembly lemmas for one guest instruction -/
noncomputable section
namespace CVPRelease.Simulation
open LinftySVP.Algorithm CVPRelease.Guest CVPRelease.Flow

variable {H G : Program} {base F : ℕ} {z : Mark} {s : State}

theorem Inv.pc_live (h : Inv G base F z s) (live : z.guest.halted = false)
    {op : Instr} (fetch : G[z.guest.pc]? = some op) :
    s.pc = boundary base z.guest.pc := by
  have lt := (List.getElem?_eq_some_iff.mp fetch).choose
  simpa [Mark.pc, live, location, Nat.min_eq_left lt.le] using h.pc

theorem Inv.location_next (h : Inv G base F z s) (live : z.guest.halted = false)
    {op : Instr} (fetch : G[z.guest.pc]? = some op) :
    location base G (z.guest.pc+1) = s.pc+16 := by
  have lt := (List.getElem?_eq_some_iff.mp fetch).choose
  rw [h.pc_live live fetch, location, Nat.min_eq_left lt]
  simp [boundary, stride, Nat.mul_add, Nat.add_assoc]

theorem one_deterministic {t g : State} {xs : List ℕ} {k : ℕ}
    (guest : run G 1 z.guest = PMF.pure g) (host : run H k s = PMF.pure t)
    (hk : k ≤ 16)
    (span : Span G base F z s 1 ⟨⟨g,xs⟩,t,k⟩) :
    Realizes H G base F z s 1 := by
  let x : Exit Mark := ⟨⟨g,xs⟩,t,k⟩
  refine ⟨PMF.pure x, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro y hy
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hy
    exact hk
  · intro y hy
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hy
    change t ∈ (run H k s).support
    rw [host]
    exact (PMF.mem_support_pure_iff ..).mpr rfl
  · intro n hn
    have h : k ≤ n := hk.trans hn
    rw [PMF.pure_bind]
    conv_lhs => rw [← Nat.add_sub_of_le h, run_add, host, PMF.pure_bind]
  · rw [PMF.pure_map, guest]
    rfl
  · intro y hy
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hy
    exact span

theorem one_random {α : Type} (q : PMF α) (g t : α → State)
    (xs : α → List ℕ) {k : ℕ}
    (guest : run G 1 z.guest = q.map g) (host : run H k s = q.map t)
    (hk : k ≤ 16)
    (span : ∀ b, Span G base F z s 1 ⟨⟨g b,xs b⟩,t b,k⟩) :
    Realizes H G base F z s 1 := by
  let f (b : α) : Exit Mark := ⟨⟨g b,xs b⟩,t b,k⟩
  refine ⟨q.map f, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro y hy
    obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact hk
  · intro y hy
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    change t b ∈ (run H k s).support
    rw [host]
    exact (PMF.mem_support_map_iff ..).mpr ⟨b,hb,rfl⟩
  · intro n hn
    have h : k ≤ n := hk.trans hn
    rw [PMF.bind_map]
    conv_lhs => rw [← Nat.add_sub_of_le h, run_add, host, PMF.bind_map]
    rfl
  · rw [PMF.map_comp, guest]
    rfl
  · intro y hy
    obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact span b

/-- Once the virtual code has stopped, no physical step is necessary. -/
theorem idle (H : Program) (h : Inv G base F z s) (hh : z.guest.halted = true) :
    Realizes H G base F z s 1 := by
  exact one_deterministic (run_halted G 1 _ hh) (k:=0) (t:=s) (xs:=z.journal)
    rfl (by decide) ⟨h, fun _ _ _ => rfl, Nat.le_succ _, by simp⟩

/-- A guest PC past the end already corresponds to the actual live return PC. -/
theorem past_end (H : Program) (h : Inv G base F z s) (hh : z.guest.halted = false)
    (hf : G[z.guest.pc]? = none) : Realizes H G base F z s 1 := by
  let g : State := {z.guest with halted := true}
  have law : run G 1 z.guest = PMF.pure g := by rw [run_one]; simp [step,FasterSVP.RAM.step,hh,hf,g]
  have hi : Inv G base F ⟨g,z.journal⟩ s := by
    refine ⟨h.high,h.live,?_,h.regs,h.image⟩
    have hc := List.getElem?_eq_none_iff.mp hf
    simpa [Mark.pc,g,hh,location,Nat.min_eq_right hc] using h.pc
  exact one_deterministic law (k:=0) (t:=s) (xs:=z.journal) rfl (by decide)
    ⟨hi, fun _ _ _ => rfl, Nat.le_succ _, by simp [potential,g]⟩

end CVPRelease.Simulation
