module

public import RSA.Skeleton.Model
public import LinftySVP.Layered.Impl.Kit

/-! Returning rows at the public ABI. The window is fixed from a public
capacity before the entry memory or the caller's placement is quantified. -/

public section

namespace RSA.Skeleton

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit

@[expose] def abiWindow (cap : ℕ) : Window := ⟨258, 1024 + 2*cap, 520 + 2*cap, by decide⟩

theorem abiWindow_unit (cap L : ℕ) :
    (abiWindow cap).unit L ≤ (1550+L)^2*(cap+1)^2 := by
  let A := addressBits (max (1024+2*cap) L)
  have ha : A ≤ max (1024+2*cap) L := Nat.size_le.mpr Nat.lt_two_pow_self
  have upper : A ≤ 1024+2*cap+L := ha.trans (by omega)
  change 1 + 3*A + (520+2*cap+A+2+1)^2 ≤ _
  calc
    _ ≤ (520+2*cap+A+5)^2 := by nlinarith
    _ ≤ ((1550+L)*(cap+1))^2 := Nat.pow_le_pow_left (by nlinarith) 2
    _ = _ := mul_pow ..

/-- A row requests at most this many instructions for its model operation count. -/
structure Price where
  coeff : ℕ
  degree : ℕ
  deriving DecidableEq, Repr

@[expose] def Price.eval (p : Price) (ops : ℕ) : ℕ := p.coeff * (ops+1)^p.degree
@[expose] def Price.join (p q : Price) : Price := ⟨max p.coeff q.coeff, max p.degree q.degree⟩
@[expose] def Price.Covers (p need : Price) : Prop := ∀ ops, need.eval ops ≤ p.eval ops

theorem Price.join_left (p q : Price) : (p.join q).Covers p := fun ops =>
  Nat.mul_le_mul (le_max_left ..) (Nat.pow_le_pow_right (Nat.succ_pos ops) (le_max_left ..))

theorem Price.join_right (p q : Price) : (p.join q).Covers q := fun ops =>
  Nat.mul_le_mul (le_max_right ..) (Nat.pow_le_pow_right (Nat.succ_pos ops) (le_max_right ..))

structure TaggedBuffer (xs : List Bool) (m : Memory) : Prop where
  header : m 0 = xs.length
  cell : ∀ i (hi : i < xs.length), m (1+i) = if xs[i] then 2 else 1

theorem TaggedBuffer.observes {xs m} (h : TaggedBuffer xs m) :
    WellFormedBuffer m ∧ readBits m = xs := by
  constructor
  · refine ⟨h.header ▸ Int.natCast_nonneg _, ?_⟩
    intro i
    rw [h.cell i (by simpa [h.header] using i.isLt)]
    split <;> simp
  · apply List.ext_getElem (by simp [readBits, h.header])
    intro i _ hi
    simp only [readBits, List.getElem_ofFn, h.cell i hi]
    cases xs[i] <;> decide

theorem TaggedBuffer.legalOutput {p q e d : ℕ} {m : Memory}
    (buf : TaggedBuffer (writeTriple p q d).value m) (correct : d = RSA.Spec.privExp p q e) :
    RSA.Spec.LegalOutput p q e m := by
  exact ⟨buf.observes.1, by simpa only [writeTriple_spec, correct] using buf.observes.2⟩

/-- A return certificate together with the result, the charge, and the
placed span of the very same supported return. -/
structure PlacedReturn (w : Window) (t : Text) (pre : Memory → Prop)
    (post : Memory → Memory → Prop) (limit : ℕ) where
  certificate : Returning ctl (lowered t) pre
  observed : ∀ s, pre s.mem → ∀ z ∈ (certificate.law s).support,
    post s.mem z.2.mem ∧ z.1 ≤ limit ∧ ∀ P, s.halted = false →
      At P s.pc (fragment ctl (lowered t) s.pc) → ∀ L, s.pc+(lowered t).size ≤ L →
        Span w L P s z.2 z.1

private structure ReturnAt (w : Window) (t : Text) (post : Memory → Memory → Prop)
    (limit : ℕ) (s : State) (z : ℕ × State) : Prop where
  value : post s.mem z.2.mem
  count : z.1 ≤ limit
  pc : z.2.pc = s.pc+(lowered t).size
  live : s.halted = false → z.2.halted = false
  placed : ∀ P, s.halted = false → At P s.pc (fragment ctl (lowered t) s.pc) →
    ∀ L, s.pc+(lowered t).size ≤ L → Span w L P s z.2 z.1

/-- Package a deterministic, caller-independent path witness as a vendor
Returning certificate. Choice here selects proof witnesses only. -/
theorem placedReturnOfSteps {w t pre post limit}
    (paths : ∀ m, pre m → ∃ u k, Steps w t m u k ∧ post m u ∧ k ≤ limit) :
    Nonempty (PlacedReturn w t pre post limit) := by
  classical
  have existsAt (s : State) (h : pre s.mem) : ∃ z, ReturnAt w t post limit s z := by
    obtain ⟨u, k, path, val, bound⟩ := paths s.mem h
    obtain ⟨v, mem, pc, live, span⟩ := path s rfl
    exact ⟨(k,v), ⟨mem ▸ val, bound, pc, live, span⟩⟩
  let pick (s : State) := if h : pre s.mem then (existsAt s h).choose else (0,s)
  have good (s : State) (h : pre s.mem) : ReturnAt w t post limit s (pick s) := by
    simpa only [pick, dite_eq_left h] using (existsAt s h).choose_spec
  let cert : Returning ctl (lowered t) pre := {
    law := fun s => PMF.pure (pick s)
    bound := fun _ => limit
    within := by
      intro s h z hz
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
      exact (good s h).count
    return_pc := by
      intro s h z hz
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
      exact (good s h).pc
    running := by
      intro s h live z hz
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
      exact (good s h).live live
    correct := by
      intro prog s fuel h live installed fits
      have span := (good s h).placed prog live installed _ le_rfl
      have left := (good s h).count
      rw [PMF.pure_bind]
      calc
        run prog fuel s = run prog ((pick s).1+(fuel-(pick s).1)) s := by congr 1; omega
        _ = _ := by rw [run_add, span.run, PMF.pure_bind]
  }
  refine ⟨⟨cert, ?_⟩⟩
  intro s h z hz
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
  exact ⟨(good s h).value, (good s h).count, (good s h).placed⟩

@[expose] def InputRegisters (m : Memory) (a : Option (ℕ × ℕ)) : Prop :=
  ∃ n e : ℕ, a = some (n,e) ∧ m 10 = n ∧ m 11 = e

@[expose] def OutputRegisters (m : Memory) (p q d : ℕ) : Prop :=
  m 20 = p ∧ m 21 = q ∧ m 22 = d

@[expose] def InputRow (t : Text) (rate : Price) : Prop :=
  ∀ n e cap : ℕ, 0 < n → RSA.Spec.inputSize n e ≤ cap →
    let x := RSA.Spec.encodeInput n e
    let r := parseInput x
    Nonempty (PlacedReturn (abiWindow cap) t (fun m => m = loadBits x)
      (fun _ u => InputRegisters u r.value) (rate.eval r.ops))

@[expose] def OutputRow (t : Text) (rate : Price) : Prop :=
  ∀ p q d cap : ℕ, (RSA.Spec.encodeOutput p q d).length ≤ cap →
    let w := abiWindow cap
    let r := writeTriple p q d
    Nonempty (PlacedReturn w t (fun m => OutputRegisters m p q d)
      (fun m u => TaggedBuffer r.value u ∧ SameOutside (Finset.range w.hi) m u)
      (rate.eval r.ops))

end RSA.Skeleton
