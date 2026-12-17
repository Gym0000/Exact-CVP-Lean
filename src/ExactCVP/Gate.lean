import ExactCVP.Base
import ExactCVP.GateBranch
import ExactCVP.GateLoop
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

/-- A strictly positive K − Q rejects. Zero takes the accepting branch. -/
def countCompare : Text :=
  .seq (.atom (.sub r[24] r[214] r[205]))
    (.ifPos r[24] (.atom (.const r[215] 0)) (.atom (.const r[215] 1)))

def countCode : Text := .seq countScan countCompare

theorem countCode_coinFree : coinFree (lowered countCode) = true := by rfl

private theorem countFlag_run {m : Memory} {w : Window} (room : 256 < w.hi)
    (z : ℤ) (wide : bits z ≤ (w.env 0).width) :
    Runs w (.atom (.const r[215] z)) m 1 (temps ∪ {215}) (fun s => s 215 = z) := by
  apply Runs.atom
  · intro d h
    cases h
  · simp [safeOp, Named.Op.lower, Op.instruction, memoryAddresses, operands, wide]
    omega
  · simp [Named.Op.lower, Op.writeAddress]
  · simp [Named.Op.lower, Op.eval]

/-- Read the actual threshold. The comparison does not write the accumulated count. -/
theorem countCompare_run {w : Window} {m : Memory} {K Q : ℕ}
    (room : 256 < w.hi) (wide : addressBits w.hi ≤ w.width)
    (hk : K ≤ w.hi) (hq : Q ≤ w.hi) (sum : m 214 = (K : ℤ)) (reg : m 205 = (Q : ℤ)) :
    Runs w countCompare m 5 (temps ∪ {215})
      (fun s => s 215 = if K ≤ Q then 1 else 0) := by
  have wk : addressBits K ≤ (w.env 0).width := address_word hk
  have wq : addressBits Q ≤ (w.env 0).width := address_word hq
  have wd : bits ((K : ℤ) - Q) ≤ (w.env 0).width := by
    have abs : ((K : ℤ) - Q).natAbs ≤ w.hi := by omega
    exact data_word ((address_bits_le abs).trans wide)
  have sub : Runs w (.atom (.sub r[24] r[214] r[205])) m 1 (temps ∪ {215})
      (fun s => s 24 = (K : ℤ) - Q) := by
    apply Runs.atom
    · intro d h
      cases h
    · simp [safeOp, Named.Op.lower, Op.instruction, memoryAddresses, operands, sum, reg, wk, wq]
      omega
    · simp [Named.Op.lower, Op.writeAddress]
    · simp [Named.Op.lower, Op.eval, sum, reg]
  apply sub.seq_same (j := 4)
  intro s _ hs
  have word : bits (s 24) ≤ (w.env 0).width := hs.symm ▸ wd
  by_cases ok : K ≤ Q
  · have off : ¬ 0 < s 24 := by omega
    have one : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
    apply gate_ifNonpos_run (r := r[24]) room off word (Finset.mem_union_left _ ctl_mem_temps)
      (countFlag_run room 1 one)
    intro t _ val
    simpa [ok, Finsupp.update_apply, show ctl = 256 from rfl] using val
  · have on : 0 < s 24 := by omega
    have run := gate_ifPos_run (r := r[24]) (no := .atom (.const r[215] 1)) room on word
      (countFlag_run room 0 (Nat.zero_le _))
    exact run.mono (Finset.Subset.refl _) (by decide) (fun _ _ val => by simpa [ok] using val)

/-- Scan both input ranges and compare. This version separates every needed word bound. -/
theorem count_run_of_bounds {w : Window} {m : Memory} {u C Q h j : ℕ} {f g : Fin u → ℕ}
    (lh : 257 < h) (lj : 257 < j) (hh : h+C ≤ w.hi) (hj : j+C ≤ w.hi)
    (hu : u ≤ w.hi) (hk : cost C f g ≤ w.hi) (hq : Q ≤ w.hi)
    (wide : addressBits w.hi ≤ w.width)
    (reg : m 204 = (C : ℤ)) (rq : m 205 = (Q : ℤ))
    (ph : m 211 = (h : ℤ)) (pj : m 212 = (j : ℤ))
    (hf : Hist m h C f) (hg : Hist m j C g) :
    Runs w countCode m (11*(C+1)) (temps ∪ rg 214 2) (fun s =>
      s 214 = (cost C f g : ℤ) ∧ s 215 = if cost C f g ≤ Q then 1 else 0) := by
  have scan := countScan_run lh lj hh hj hu hk reg ph pj hf hg
  have both := scan.seq_same (t₂ := countCompare) (j := 5)
    (next := fun s => s 214 = (cost C f g : ℤ) ∧ s 215 = if cost C f g ≤ Q then 1 else 0)
    (by
      intro s fr sum
      have threshold := (fr 205 (by simp [countWrites])).trans rq
      have cmp := countCompare_run (by omega) wide hk hq sum threshold
      apply cmp.mono _ le_rfl
      · intro t frame flag
        exact ⟨(frame 214 (by simp)).trans sum, flag⟩
      · exact Finset.union_subset_union (Finset.Subset.refl _) (by simp))
  exact both.mono (Finset.Subset.refl _) (by omega) (fun _ _ out => out)

/-- The caller's layout and window budget suffice for the whole fixed text.
Register 202 is preserved. No instruction needs to read it. -/
theorem count_run {w : Window} {m : Memory} {u C Q h j : ℕ} {f g : Fin u → ℕ}
    (hf : Hist m h C f) (hg : Hist m j C g)
    (reg : m 204 = (C : ℤ)) (rq : m 205 = (Q : ℤ))
    (ph : m 211 = (h : ℤ)) (pj : m 212 = (j : ℤ))
    (lh : 257 < h) (sep : h+C+C+u ≤ j)
    (hi : 512+Q+2*u*u+j+C+C+u ≤ w.hi) (wide : 16+addressBits w.hi ≤ w.width) :
    Runs w countCode m (11*(C+1)) (temps ∪ rg 214 2) (fun s =>
      s 214 = (cost C f g : ℤ) ∧ s 215 = if cost C f g ≤ Q then 1 else 0) := by
  rw [Nat.mul_assoc 2 u u] at hi
  have hk := count_cost_bound C f g
  exact count_run_of_bounds lh (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) reg rq ph pj hf hg

/-- The client text starts immediately after a successful test of the flag. -/
def countThen (body : Text) : Text := .seq countCode (.ifPos r[215] body .skip)

theorem countThen_coinFree {body : Text} (clean : coinFree (lowered body) = true) :
    coinFree (lowered (countThen body)) = true := by
  apply coinFree_seq countCode_coinFree
  change (coinFree (lowered body) && true) = true
  rw [clean]
  rfl

section

variable {w : Window} {m : Memory} {u C Q h j : ℕ} {f g : Fin u → ℕ}
    (hf : Hist m h C f) (hg : Hist m j C g)
    (reg : m 204 = (C : ℤ)) (rq : m 205 = (Q : ℤ))
    (ph : m 211 = (h : ℤ)) (pj : m 212 = (j : ℤ))
    (lh : 257 < h) (sep : h+C+C+u ≤ j)
    (hi : 512+Q+2*u*u+j+C+C+u ≤ w.hi) (wide : 16+addressBits w.hi ≤ w.width)

include hf hg reg rq ph pj lh sep hi wide

/-- On success the body receives the frame, the exact count and the positive flag.
Its postcondition holds verbatim at return, even if it mentions the control cell. -/
theorem countThen_success {body : Text} {bodyTicks : ℕ} {bodyWrites : Finset ℕ}
    {postBody : Memory → Prop} (ok : cost C f g ≤ Q)
    (body_run : ∀ s, SameOutside (temps ∪ rg 214 2) m s →
      s 214 = (cost C f g : ℤ) → s 215 = 1 → Runs w body s bodyTicks bodyWrites postBody) :
    Runs w (countThen body) m (11*(C+1)+(1+bodyTicks))
      ((temps ∪ rg 214 2) ∪ bodyWrites) postBody := by
  apply (count_run hf hg reg rq ph pj lh sep hi wide).seq
  rintro s fr ⟨sum, flag⟩
  simp [ok] at flag
  have room : 256 < w.hi := by omega
  have on : 0 < s 215 := by omega
  have word : bits (s 215) ≤ (w.env 0).width := by
    rw [flag]
    exact address_word (i := 1) (by omega)
  exact gate_ifPos_run (r := r[215]) room on word (body_run s fr sum flag)

/-- On failure there is no premise about the body. The entire write prefix stays
inside the counting footprint, including the final transfer over the body. -/
theorem countThen_failure (body : Text) (reject : Q < cost C f g) :
    Runs w (countThen body) m (11*(C+1)+3) (temps ∪ rg 214 2)
      (fun s => s 214 = (cost C f g : ℤ) ∧ s 215 = 0) := by
  apply (count_run hf hg reg rq ph pj lh sep hi wide).seq_same
  rintro s _ ⟨sum, flag⟩
  simp [Nat.not_le.mpr reject] at flag
  have room : 256 < w.hi := by omega
  have off : ¬ 0 < s 215 := by omega
  have word : bits (s 215) ≤ (w.env 0).width := by
    rw [flag]
    exact Nat.zero_le _
  have skip := gate_skip_run (body := body) (r := r[215]) room off word
  apply skip.mono (Finset.singleton_subset_iff.mpr count_ctl_mem) le_rfl
  intro t _ ht
  simp [ht, Finsupp.update_apply, show ctl = 256 from rfl, sum, flag]

end

end Pilot.B
