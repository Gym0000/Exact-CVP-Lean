import ExactCVP.ReleaseGroupBill

/-! # Calling the real guest from the two representative tables -/
namespace CVPRelease.GroupVisit
open LinftySVP.Algorithm (Program State Memory WellFormed)
open CVP.Parameters (Fits block)
open GroupGate (Data)
open GroupState (Store Room)
open GroupEngine (Budget)
open Spec (Basis Coeff)
open FlagImage (Stage)
open RectSetup (rectangle)
open Twice (prepare pairsLaw Pair)
open OnlineLimit (debit)
variable {m n : ℕ}

theorem marginal (A : Basis m n) (t t₁ t₂ : Fin m → ℚ) (shift : Coeff n)
    (C : Twice.Cleared m n) (eq : C = prepare A t t₁ t₂)
    (ps : List (Pair n)) (ys : List (Coeff n))
    (hp : 0 < ps.length) (hy : 0 < ys.length) (Z : Program) (T : ℕ → ℕ) :
    (RectKeep.law Z T C (rectangle C shift ps ys hp hy) shift).map (fun x => some x.2) =
    pairsLaw A shift t t₁ t₂ (Nat.two_pow_pos (block n)) ps ys Z T := by
  subst C
  rw [RecoverRows.pairs_law ps ys (RecoverRows.keep_pos ((prepare A t t₁ t₂).midRow shift) hp)
    (RecoverRows.keep_pos (prepare A t t₁ t₂).diffRow hp) hy]
  rw [RectKeep.law,PMF.map_comp,Twice.Tables.law,PMF.map_comp]
  rfl

structure Reply (D : Data m n) (Z : Program) (z : State)
    (b : Budget) (step f c : ℕ) (x : Coeff n) (v : State) : Prop where
  live : v.halted = false
  well : WellFormed v
  pc : v.pc = z.pc + 884 + (1477 + 16*Z.length)
  credit : v.mem 135 = (c:ℤ)
  keep : ∀ i, 165 ≤ i → i ≤ 188 → v.mem i = z.mem i
  prior : ∀ i, (i = 257 ∨ 265 ≤ i) → i < f → v.mem i = z.mem i
  row : ∃ p F : ℕ, v.mem 214 = (p:ℤ) ∧ v.mem 111 = (F:ℤ) ∧ 265 ≤ p ∧ f ≤ p ∧
    p+n ≤ F ∧ F ≤ f+step ∧ Guest.Clean F v.mem ∧ Edge.RowAt v.mem p x ∧ Edge.Fits b.width x

def Returned (D : Data m n) (Z : Program) (z : State)
    (b : Budget) (step f c : ℕ) (x : Option (Coeff n)) (v : State) :=
  ∃ row, x = some row ∧ Reply D Z z b step f c row v

def cost (D : Data m n) (Z : Program) (K w pc bill : ℕ) (b : Budget) :=
  (1+bill)*tileRate D Z K w (pc+884) b + overhead D b

variable {D : Data m n} {a : D.Draw} {A : Basis m n} {t t₁ t₂ : Fin m → ℚ}
    {s z q v : State} {P Z : Program} {x : Option (Coeff n)} {b : Budget}
    {step j f c i target w bill K : ℕ} {ds : List (Coeff n)} {d : Coeff n}
    {T : ℕ → ℕ} {ρ δ : ℝ}

theorem reply (go : Forward D a z q f c d bill)
    (src : Source D A t t₁ t₂ s b target w)
    (h : Store D a P s A t b step (d::ds) c x z.mem j f)
    (cover : increment D w ≤ step)
    {hp : 0 < (pairs D a d).length} {X : arrays D a d}
    (input : RectSetup.Raw (plan D a f d) D.C X
      (rectangle D.C D.shift (pairs D a d) D.ys hp src.positive) D.shift q.mem)
    {ans : RecoverRows.Answer (mid D a d) (diff D a d) D.v n}
    (out : RectKeep.Result Z (plan D a f d) D.C X
      (rectangle D.C D.shift (pairs D a d) D.ys hp src.positive) D.shift q ans v) :
    Reply D Z z b step f (c-bill) ans.2 v := by
  have widths := RectEnvelope.widths src.signed input.represents (go.inputs src h input)
  obtain ⟨F,word,room,limit,clean,_⟩ := out.frontier
  have maxF := RectEnvelope.maximum_le (p:=RectKeep.shifted (plan D a f d))
    (F:=(plan D a f d).free) (counts h.accepted d) widths.1 le_rfl
  have enough := limit.trans maxF
  have pair := next h.accepted d f
  rw [← end_eq] at pair
  have low := input.space.high
  refine ⟨out.live,out.well,?_,(out.bank 135 (by decide) (by decide)).trans go.balance,?_,?_,
    _,F,out.answer,word,by omega,by omega,room,?_,clean,fun i => (out.stored i).1,?_⟩
  · rw [out.pc,go.pc,RectKeep.program_length]
  · intro i lo hi
    exact (out.bank _ (by omega) (by omega)).trans (go.keep _ lo hi)
  · intro i hi lt
    rcases hi with rfl | hi
    · exact out.gap.trans (go.prior _ (by decide) lt)
    · exact (out.old _ hi (by omega)).trans (go.prior _ (by omega) lt)
  · unfold increment at cover;omega
  · intro i
    rw [← (out.stored i).1]
    exact (out.stored i).2.trans ((Nat.add_le_add_right widths.2 _).trans src.room)

theorem invoke (fit : Fits D.c ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ N : ℕ, 2 ≤ N → (T N : ℝ) ≤ K * (N : ℝ) ^ (3 - δ))
    (src : Source D A t t₁ t₂ s b target w)
    (r : Room D b step) (cover : increment D w ≤ step)
    (h : Store D a P s A t b step (d::ds) c x z.mem j f)
    (go : Forward D a z q f c d (debit A t t₁ t₂ D.c D.shift D.v (raw D a) d))
    (live : q.halted = false) (well : WellFormed q)
    (place : Guest.Placed P q.pc (RectKeep.program q.pc Z)) :
    let bill := debit A t t₁ t₂ D.c D.shift D.v (raw D a) d
    ∃ ν, Stage P q (cost D Z K w z.pc bill b)
      (DenseCoeff.keyLaw A t t₁ t₂ D.shift D.ys Z T (raw D a) d)
      (Returned D Z z b step f (c-bill)) ν := by
  intro bill
  obtain ⟨hp,X,input⟩ := go.data src.positive
  obtain ⟨μ,run⟩ := RectKeep.execute fit calls rate input live well place
  have charged := run.stage_of_width (go.width src r h)
  have price := go.cost src h r ((Nat.le_add_right ..).trans cover) input Z K
  have step' := SearchFork.weaken charged price
  rw [go.pc] at step'
  let map := fun y : RecoverRows.Answer (mid D a d) (diff D a d) D.v n => some y.2
  refine ⟨_,step'.segment.map map,?_,?_⟩
  · rw [PMF.map_comp]
    have eq := congrArg (fun p => PMF.map map p) step'.law
    rw [PMF.map_comp] at eq
    exact eq.trans (marginal A t t₁ t₂ D.shift D.C src.scale (pairs D a d) D.ys hp
      src.positive Z T)
  · intro y hy
    obtain ⟨e,he,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact ⟨⟨e.value.2,rfl,reply go src h cover input (run.result e he)⟩,(step'.post e he).2⟩

#print axioms marginal
#print axioms reply
#print axioms invoke
end CVPRelease.GroupVisit
