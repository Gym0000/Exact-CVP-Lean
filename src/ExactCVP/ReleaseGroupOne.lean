import ExactCVP.ReleaseGroupCycle

/-! # The online group budget with one placed visit body -/
namespace CVPRelease.GroupCycle
open LinftySVP.Algorithm (Program State)
open GroupGate (Data)
open GroupEngine (Budget)
open GroupState (Room Result AtPC)
open FlagImage (Local Stage)
open Spec (Basis Coeff)
open TileRows (hashPairs)
open OnlineLimit (preparation debit improve engine)

variable {m n : ℕ}

structure Enough (D : Data m n) (pc endPC work : ℕ) (b : Budget) : Prop where
  visit : first D pc + work + last D b pc ≤ b.group
  stop : first D pc + last D b endPC ≤ b.finish

/-- A rejected item does not return to the header. The successful
case ends just before the backward jump. -/
structure One (D : Data m n) (a : D.Draw) (P Z : Program) (T : ℕ → ℕ)
    (s : State) (A : Basis m n) (t t₁ t₂ : Fin m → ℚ)
    (v : Visit) (pc endPC work step : ℕ) (b : Budget) : Prop where
  reject : ∀ d ds c x z, AtPC D a P s A t b step (pc+2) (d::ds) c x z →
    c < debit A t t₁ t₂ D.c D.shift D.v (hashPairs a D.xs) d →
    ∃ y, Local P z y (preparation (hashPairs a D.xs) work d) ∧ Result D s endPC b none y
  accept : ∀ d ds c x z, AtPC D a P s A t b step (pc+2) (d::ds) c x z →
    let raw := hashPairs a D.xs
    let bill := debit A t t₁ t₂ D.c D.shift D.v raw d
    bill ≤ c →
    ∃ μ, Stage P z (preparation raw work d + bill*b.tile)
      (DenseCoeff.keyLaw A t t₁ t₂ D.shift D.ys Z T raw d)
      (fun y => AtPC D a P s A t b step (back v endPC pc) ds (c-bill) (improve A t x y)) μ

variable {P Z : Program} {T : ℕ → ℕ} {s : State} {D : Data m n} {a : D.Draw}
    {A : Basis m n} {t t₁ t₂ : Fin m → ℚ} {v : Visit} {pc endPC work step : ℕ} {b : Budget}

theorem charge (e : Enough D pc endPC work b) (raw : List (Twice.Pair n)) (d : Coeff n) :
    first D pc + preparation raw work d + last D b pc ≤ preparation raw b.group d := by
  have h := Nat.mul_le_mul_left ((Twice.selectPairs raw d).length+1) e.visit
  rw [Nat.mul_add,Nat.mul_add] at h
  have h₁ := Nat.le_mul_of_pos_left (first D pc) (Nat.succ_pos (Twice.selectPairs raw d).length)
  have h₂ := Nat.le_mul_of_pos_left (last D b pc) (Nat.succ_pos (Twice.selectPairs raw d).length)
  exact (Nat.add_le_add (Nat.add_le_add h₁ le_rfl) h₂).trans h

theorem cases (p : Sites P v endPC pc) (r : Room D b step)
    (enough : Enough D pc endPC work b) (one : One D a P Z T s A t t₁ t₂ v pc endPC work step b) :
    (engine P Z D.c T A t t₁ t₂ D.shift D.ys (hashPairs a D.xs) b.group b.tile b.finish
      (AtPC D a P s A t b step pc) (Result D s endPC b)).Cases := by
  constructor
  · intro c x z start
    obtain ⟨y,mv,out⟩ := leave p r start
    obtain ⟨k,le,path⟩ := mv.run
    exact ⟨y,⟨⟨k,le.trans enough.stop,path⟩,mv.time.trans (Nat.add_le_add_left enough.stop _),
      mv.live⟩,out⟩
  · intro d ds c x z start bad
    obtain ⟨u,h,on⟩ := enter p start
    obtain ⟨y,run,out⟩ := one.reject d ds c x u on bad
    have sum := h.join run
    have cost := charge enough (hashPairs a D.xs) d
    have le : first D pc + preparation (hashPairs a D.xs) work d ≤
        preparation (hashPairs a D.xs) b.group d + b.finish :=
      ((Nat.le_add_right ..).trans cost).trans (Nat.le_add_right ..)
    obtain ⟨k,limit,path⟩ := sum.run
    exact ⟨y,⟨⟨k,limit.trans le,path⟩,sum.time.trans (Nat.add_le_add_left le _),sum.live⟩,out⟩
  · intro d ds c x z start ok
    obtain ⟨u,h,on⟩ := enter p start
    obtain ⟨ν,run⟩ := one.accept d ds c x u on ok
    let bill := debit A t t₁ t₂ D.c D.shift D.v (hashPairs a D.xs) d
    obtain ⟨μ,more⟩ := run.next (c:=last D b pc)
      (after:=fun y => AtPC D a P s A t b step pc ds (c-bill) (improve A t x y)) id
      (fun _ _ ready => exit_jump ready r p.again)
    rw [PMF.map_id] at more
    obtain ⟨τ,full⟩ := more.before h
    have cost := charge enough (hashPairs a D.xs) d
    refine ⟨τ,SearchFork.weaken full ?_⟩
    change first D pc + (preparation (hashPairs a D.xs) work d + bill*b.tile + last D b pc) ≤
      preparation (hashPairs a D.xs) b.group d + bill*b.tile
    omega

#print axioms charge
#print axioms cases
end CVPRelease.GroupCycle
