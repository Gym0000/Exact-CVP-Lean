import ExactCVP.ReleaseRootFeeUniform

/-! # Charging the very outcomes of the existing placed callers -/
namespace CVPRelease.RootFee

open CVP.Parameters (Schedule Cost Fits HasRate)
open RootReturn (Data Hot Cold Back)
open LinftySVP.Algorithm (Program State bits run)
open Spec (Coeff)

variable {j : Mode} {c : Schedule} {X : Cost} {ρ δ : ℝ} {m n L H B F k : ℕ}
    {s u l e z : State} {P : Program} {D : Data m n} {raw : List (Coeff n)}

/-- These are the original postconditions with only intermediate states hidden. -/
def Outcome (j : Mode) (D : Data m n) (H B F : ℕ) (raw : List (Coeff n))
    (P : Program) (s z : State) : Prop :=
  match j with
  | .cold => ∃ u l e, Cold D H B F raw P s u l e z
  | .hot => ∃ u, Hot D H B F raw P s u z

theorem Path.outcome (p : Path j D H B F raw P s z k) : Outcome j D H B F raw P s z := by
  cases j
  · obtain ⟨u,l,e,r⟩ := p
    exact ⟨u,l,e,r.cold⟩
  · obtain ⟨u,r⟩ := p
    exact ⟨u,r.hot⟩

/-- The measured output field is the maximum over every hot row, or
over the one cold row including its empty-list default. -/
def outputWidth (j : Mode) (n : ℕ) (z : State) :=
  match j with
  | .cold => FinishRate.rowWidth [RootReturn.winner n z.mem]
  | .hot => FinishRate.rowWidth (TrimRAM.readRows n z.mem)

theorem cold_read (r : Cold D H B F raw P s u l e z) :
    RootReturn.winner n z.mem = D.answer raw := by
  rw [winner_eq]
  exact funext r.chain.pick.result.answer

theorem Outcome.paid (o : Outcome j D H B F raw P s z) :
    Back D H B F raw s ∧ FlagImage.Local P s z (cost j D H B F raw s.pc) ∧
    z.pc = s.pc + (image j s.pc).length ∧
    (z.mem (cursor j)).toNat = next j D B F raw ∧
    Guest.Clean (z.mem (cursor j)).toNat z.mem ∧ RootReturn.Kept F s.mem z.mem := by
  cases j
  · obtain ⟨u,l,e,r⟩ := o
    exact ⟨r.adapter.back,r.paid,by rw [image,RootReturn.cold_length,r.pc],
      r.chain.pick.result.endpoints.2.2,r.chain.pick.result.clean,r.high⟩
  · obtain ⟨u,r⟩ := o
    have eq : (z.mem 248).toNat = (D.site B F raw).free := by rw [r.result.free,Int.toNat_natCast]
    exact ⟨r.adapter.back,r.paid,by rw [image,RootReturn.hot_length,r.pc],eq,
      eq.symm ▸ r.result.tail,r.high⟩

theorem Outcome.width (o : Outcome j D H B F raw P s z) (h : Input j c X L D raw) :
    outputWidth j n z ≤ digits X n L := by
  cases j
  · obtain ⟨u,l,e,r⟩ := o
    rw [outputWidth,cold_read r,FinishRate.rowWidth_le]
    simpa only [List.forall_mem_singleton] using h.signed_output.2
  · obtain ⟨u,r⟩ := o
    rw [outputWidth,r.result.decoded]
    exact FinishRate.rowWidth_le.mpr h.signed_output.1

/-- The cost, elapsed time, cursor displacement and row width come from
one outcome. No output hypothesis or budget is included in this witness. -/
structure Reading where
  bill : ℕ
  elapsed : ℕ
  cells : ℕ
  address : ℕ
  signed : ℕ

noncomputable def read (j : Mode) (D : Data m n) (H B F : ℕ) (raw : List (Coeff n))
    (s z : State) : Reading :=
  ⟨cost j D H B F raw s.pc,z.time-s.time,(z.mem (cursor j)).toNat-F,
    (z.mem (cursor j)).toNat.size,outputWidth j n z⟩

inductive Seen (j : Mode) (c : Schedule) (X : Cost) (n L : ℕ) : Reading → Prop
  | placed {m H B F : ℕ} {D : Data m n} {raw : List (Coeff n)} {s z : State} {P : Program}
      (input : Input j c X L D raw)
      (pc : s.pc.size ≤ X n L) (free : F.size ≤ X n L)
      (site : Guest.Placed P s.pc (image j s.pc))
      (result : Outcome j D H B F raw P s z) :
      Seen j c X n L (read j D H B F raw s z)

structure Bound (j : Mode) (c : Schedule) (X : Cost) (n L : ℕ) (v : Reading) : Prop where
  clock : v.elapsed ≤ v.bill
  bill : v.bill ≤ price j c X n L
  allocation : v.cells ≤ room j c n L
  extra : v.cells - dictionaries n ≤ growth j c n L
  address : v.address ≤ pointer j c X n L
  signed : v.signed ≤ digits X n L

variable {v : Reading}

theorem Seen.bound (a : Seen j c X n L v) : Bound j c X n L v := by
  cases a with
  | @placed m H B F D raw s z P h pc free _ out =>
    obtain ⟨back,pay,_,eq,_⟩ := out.paid
    have b := h.estimate (ports_of_back back free pc)
    constructor
    · exact Nat.sub_le_iff_le_add'.mpr pay.time
    · exact b.time
    · simp only [read,eq]; exact b.increase
    · simp only [read,eq]; exact b.extra
    · simp only [read,eq]; exact b.cursor
    · exact out.width h

/-- Zero at omitted sizes. The supremum is for analysis only. -/
noncomputable def worst (j : Mode) (c : Schedule) (X : Cost) (f : Reading → ℕ) (n L : ℕ) :=
  sSup {t | ∃ v, Seen j c X n L v ∧ t = f v}

theorem worst_le {f : Reading → ℕ} {b : ℕ}
    (upper : ∀ v, Seen j c X n L v → f v ≤ b) : worst j c X f n L ≤ b := by
  apply csSup_le'
  rintro _ ⟨v,a,rfl⟩
  exact upper v a

theorem Seen.le_worst (a : Seen j c X n L v) {f : Reading → ℕ} {b : ℕ}
    (upper : ∀ v, Seen j c X n L v → f v ≤ b) : f v ≤ worst j c X f n L := by
  apply le_csSup _ (show ∃ y, Seen j c X n L y ∧ f v = f y from ⟨v,a,rfl⟩)
  refine ⟨b,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact upper y hy

structure ActualRates (j : Mode) (c : Schedule) (X : Cost) : Prop extends Rates j c X where
  bill : HasRate (worst j c X Reading.bill) (exponent c j)
  elapsed : HasRate (worst j c X Reading.elapsed) (exponent c j)
  cells : HasRate (worst j c X Reading.cells) 1
  cursor : HasRate (worst j c X Reading.address) 0
  output : HasRate (worst j c X Reading.signed) 0

theorem actual_rates (fit : Fits c ρ δ) (hx : HasRate X 0) (j : Mode) :
    ActualRates j c X := by
  have b := rates fit hx j
  exact ⟨b,b.time.mono (fun _ _ => worst_le fun _ a => a.bound.bill),
    b.time.mono (fun _ _ => worst_le fun _ a => a.bound.clock.trans a.bound.bill),
    b.allocation.mono (fun _ _ => worst_le fun _ a => a.bound.allocation),
    b.address.mono (fun _ _ => worst_le fun _ a => a.bound.address),
    b.signed.mono (fun _ _ => worst_le fun _ a => a.bound.signed)⟩

/-- Pointwise payment against the actual worst-case functions. -/
structure Paid (j : Mode) (c : Schedule) (X : Cost) (L : ℕ)
    (D : Data m n) (H B F : ℕ) (raw : List (Coeff n)) (P : Program) (s z : State) : Prop where
  outcome : Outcome j D H B F raw P s z
  estimate : Estimate j c X L D H B F raw s.pc
  seen : Seen j c X n L (read j D H B F raw s z)
  bill : cost j D H B F raw s.pc ≤ worst j c X Reading.bill n L
  elapsed : z.time - s.time ≤ worst j c X Reading.elapsed n L
  cells : next j D B F raw - F ≤ worst j c X Reading.cells n L
  address : (z.mem (cursor j)).toNat.size ≤ worst j c X Reading.address n L
  output : outputWidth j n z ≤ worst j c X Reading.signed n L

theorem consume (h : Input j c X L D raw) (pc : s.pc.size ≤ X n L) (free : F.size ≤ X n L)
    (pl : Guest.Placed P s.pc (image j s.pc)) (out : Outcome j D H B F raw P s z) :
    Paid j c X L D H B F raw P s z := by
  have a := Seen.placed h pc free pl out
  have eq := out.paid.2.2.2.1
  refine ⟨out,h.estimate (ports_of_back out.paid.1 free pc),a,
    a.le_worst (f := Reading.bill) (fun _ b => b.bound.bill),
    a.le_worst (f := Reading.elapsed) (fun _ b => b.bound.clock.trans b.bound.bill),?_,
    a.le_worst (f := Reading.address) (fun _ b => b.bound.address),
    a.le_worst (f := Reading.signed) (fun _ b => b.bound.signed)⟩
  rw [← eq]
  exact a.le_worst (f := Reading.cells) (fun _ b => b.bound.allocation)

theorem consume_hot (h : Input .hot c X L D raw) (pc : s.pc.size ≤ X n L)
    (free : F.size ≤ X n L) (pl : Guest.Placed P s.pc (RootReturn.hot s.pc))
    (r : Hot D H B F raw P s u z) : Paid .hot c X L D H B F raw P s z :=
  consume h pc free pl ⟨u,r⟩

theorem consume_cold (h : Input .cold c X L D raw) (pc : s.pc.size ≤ X n L)
    (free : F.size ≤ X n L) (pl : Guest.Placed P s.pc (RootReturn.cold s.pc))
    (r : Cold D H B F raw P s u l e z) : Paid .cold c X L D H B F raw P s z :=
  consume h pc free pl ⟨u,l,e,r⟩

#print axioms cold_read
#print axioms Outcome.paid
#print axioms Outcome.width
#print axioms Seen.bound
#print axioms actual_rates
#print axioms consume_hot
#print axioms consume_cold

end CVPRelease.RootFee
