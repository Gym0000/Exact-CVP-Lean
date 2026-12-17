import ExactCVP.ReleaseGroupUpdate

/-! # A single shared rectangle call site and a paid score update -/
namespace CVPRelease.GroupVisit
open LinftySVP.Algorithm (Program State)
open GroupGate (Data)
open GroupState (Store Room AtPC)
open GroupEngine (Budget)
open Spec (Basis Coeff)
open OnlineLimit (improve debit preparation)
open FlagImage (Local Stage)
open CVP.Parameters (Fits)

variable {m n : ℕ}

def scorePC (Z : Program) (pc : ℕ) := pc+884+(1477+16*Z.length)
def donePC (Z : Program) (pc : ℕ) := scorePC Z pc+65

def body (Z : Program) : GroupCycle.Visit := fun endPC pc =>
  admit endPC pc ++ (RectKeep.program (pc+884) Z ++ GroupWinner.code (scorePC Z pc))

theorem body_length (Z : Program) (endPC pc : ℕ) :
    (body Z endPC pc).length = 2426+16*Z.length := by
  rw [body,List.length_append,List.length_append,admit_length,RectKeep.program_length,
    GroupWinner.code_length];omega

theorem back_eq (Z : Program) (endPC pc : ℕ) :
    GroupCycle.back (body Z) endPC pc = donePC Z (pc+2) := by
  rw [GroupCycle.back,body_length,donePC,scorePC];omega

def work (D : Data m n) (Z : Program) (K w pc endPC : ℕ) (b : Budget) :=
  allowance D b pc endPC w + (tileRate D Z K w (pc+884) b + overhead D b +
    scoreCost D b (donePC Z pc))

variable {D : Data m n} {a : D.Draw} {A : Basis m n} {t t₁ t₂ : Fin m → ℚ}
    {s z q v y : State} {P Z : Program} {x : Option (Coeff n)} {b : Budget}
    {step j f c i target w bill pc endPC K : ℕ} {ds : List (Coeff n)} {d row : Coeff n}
    {T : ℕ → ℕ} {ρ δ : ℝ}

theorem score (out : Reply D Z z b step f (c-bill) row v)
    (src : Source D A t t₁ t₂ s b target w) (r : Room D b step)
    (h : Store D a P s A t b step (d::ds) c x z.mem j f)
    (site : Guest.Placed P (scorePC Z z.pc) (GroupWinner.code (scorePC Z z.pc))) :
    ∃ y, Local P v y (scoreCost D b (donePC Z z.pc)) ∧
      AtPC D a P s A t b step (donePC Z z.pc) ds (c-bill) (improve A t x (some row)) y := by
  obtain ⟨p,F,le,cap,clean,args,prev⟩ := out.args src h
  have loc : v.pc = scorePC Z z.pc := out.pc
  rw [← loc] at site
  have edge : v.pc + 65 ≤ donePC Z z.pc := by rw [loc];exact le_rfl
  obtain ⟨y,mv,whereAt,post,inv⟩ := GroupWinner.step args prev out.live site edge
  have next := advance r out h le cap clean args.ptr prev post inv
  have size := next.end_le r
  have bound : j+ds.length+1 ≤ D.Q := by
    have bound := GroupState.count h.accepted
    have len := next.offset
    omega
  have less := GroupWinner.fee_mono (c:=D.c) (w:=b.width) (m:=m) (n:=n)
    size (le_refl (donePC Z z.pc)) le_rfl (le_refl D.v) bound
  obtain ⟨k,lim,path⟩ := mv.run
  exact ⟨y,⟨⟨k,lim.trans less,path⟩,mv.time.trans (Nat.add_le_add_left less _),mv.live⟩,
    by rw [whereAt,loc];rfl,mv.live,mv.well out.well,j+1,F,next⟩

theorem budget (D : Data m n) (Z : Program) (K w pc endPC bill : ℕ) (b : Budget)
    (a : D.Draw) (d : Coeff n) :
    preparation (raw D a) (allowance D b pc endPC w) d +
      (cost D Z K w pc bill b + scoreCost D b (donePC Z pc)) ≤
    preparation (raw D a) (work D Z K w pc endPC b) d + bill*tileRate D Z K w (pc+884) b := by
  have le := Nat.le_mul_of_pos_left
    (tileRate D Z K w (pc+884) b + overhead D b + scoreCost D b (donePC Z pc))
    (show 0 < (Twice.selectPairs (raw D a) d).length + 1 from Nat.succ_pos _)
  unfold preparation work cost
  rw [Nat.mul_add,Nat.add_mul 1 bill,one_mul]
  omega

theorem pass (fit : Fits D.c ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ N : ℕ, 2 ≤ N → (T N : ℝ) ≤ K * (N : ℝ) ^ (3 - δ))
    (src : Source D A t t₁ t₂ s b target w)
    (r : Room D b step) (cover : increment D w ≤ step)
    (h : AtPC D a P s A t b step pc (d::ds) c x z)
    (ok : debit A t t₁ t₂ D.c D.shift D.v (raw D a) d ≤ c)
    (site : Guest.Placed P pc (body Z endPC pc)) :
    let bill := debit A t t₁ t₂ D.c D.shift D.v (raw D a) d
    ∃ μ, Stage P z (preparation (raw D a) (work D Z K w pc endPC b) d +
        bill*tileRate D Z K w (pc+884) b)
      (DenseCoeff.keyLaw A t t₁ t₂ D.shift D.ys Z T (raw D a) d)
      (fun y => AtPC D a P s A t b step (donePC Z pc) ds (c-bill) (improve A t x y)) μ := by
  intro bill
  obtain ⟨loc,live,well,j,f,state⟩ := h
  subst pc
  unfold body at site
  have hi : RectSetup.High (D.src a) := ⟨src.high.1,src.high.2.1,src.high.2.2⟩
  obtain ⟨q,first,go⟩ := forward r ((Nat.le_add_right ..).trans cover) src.input.layout
    hi src.scale src.fit.toBounds state src.positive ok live (Compile.placed_left site)
  have tail := Compile.placed_right site
  rw [admit_length] at tail
  have rect := Compile.placed_left tail
  rw [← go.pc] at rect
  have update := Compile.placed_right tail
  rw [RectKeep.program_length] at update
  obtain ⟨ν,rectCall⟩ := invoke fit calls rate src r cover state go first.live (first.well well) rect
  obtain ⟨μ,scored⟩ := rectCall.next (c:=scoreCost D b (donePC Z z.pc)) id
    (after:=fun y => AtPC D a P s A t b step (donePC Z z.pc) ds (c-bill) (improve A t x y))
    (fun y _ reply => by
      obtain ⟨row,eq,out⟩ := reply
      rw [id_eq,eq]
      exact score out src r state update)
  rw [PMF.map_id] at scored
  obtain ⟨τ,all⟩ := scored.before first
  exact ⟨τ,SearchFork.weaken all (budget D Z K w z.pc endPC bill b a d)⟩

#print axioms body
#print axioms body_length
#print axioms score
#print axioms budget
#print axioms pass
end CVPRelease.GroupVisit
