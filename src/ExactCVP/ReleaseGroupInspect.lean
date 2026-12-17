import ExactCVP.ReleaseGroupVisit

/-! # A single paid inspection before deciding whether to ask ZWT -/
namespace CVPRelease.GroupVisit
open LinftySVP.Algorithm (Program State Memory WellFormed)
open GroupGate (Data Layout)
open GroupState (Store Room)
open GroupEngine (Budget)
open Spec (Basis Coeff)
open TileRows (hashPairs)
open FlagImage (Local)
open OnlineLimit (debit preparation)

variable {m n : ℕ}

def program (pc : ℕ) := GroupLoad.program pc ++ GroupCredit.code (pc+828) (pc+779)
theorem length (pc : ℕ) : (program pc).length = 822 := by
  rw [program,List.length_append,GroupLoad.program_length,GroupCredit.length]

def fresh (D : Data m n) (a : D.Draw) (d : Coeff n) (f : ℕ) :=
  (bases D a f).next (raw D a).length (Twice.selectPairs (raw D a) d).length m

def cells (D : Data m n) := 4*(D.Q*m) + 12*D.Q

def loader (D : Data m n) (b : Budget) (pc w : ℕ) :=
  GroupLoad.polynomial m (D.u.size + 2*(w+2) + n + 1) (max (D.p+b.growth) pc).size

def inspectPrice (D : Data m n) (b : Budget) (pc w : ℕ) :=
  loader D b pc w + GroupCredit.charge D.c (pc+828) (pc+779) n

variable {D : Data m n} {a : D.Draw} {A : Basis m n} {t t₁ t₂ : Fin m → ℚ}
    {s z y v : State} {P : Program} {x : Option (Coeff n)} {b : Budget}
    {step j f c i g k w : ℕ} {ds : List (Coeff n)} {d : Coeff n}

theorem next (ok : D.Pass a) (d : Coeff n) (f : ℕ) :
    f ≤ fresh D a d f ∧ fresh D a d f ≤ f + cells D := by
  have count : (raw D a).length ≤ D.Q := D.fits a ok
  have sub : (Twice.selectPairs (raw D a) d).length ≤ D.Q :=
    (List.length_filter_le ..).trans count
  have := Nat.mul_le_mul_right m count
  have := Nat.mul_le_mul_right m sub
  rw [fresh,GroupLoad.next_eq]
  rw [show (bases D a f).F = f from rfl]
  unfold cells;omega

theorem loader_mono {a b w : ℕ} (h : a ≤ b) :
    GroupLoad.polynomial m w a ≤ GroupLoad.polynomial m w b := by
  unfold GroupLoad.polynomial GroupLoad.price
  rw [Nat.pow_eq,Nat.pow_eq]
  gcongr

theorem paid (h : Store D a P s A t b step ds c x z.mem j f)
    (r : Room D b step) (bd : LabelMaterial.Bounds w D.C D.xs.get D.shift)
    (ret : Loaded D a h.accepted P z y j f d k) :
    Local P z y (preparation (raw D a) (loader D b z.pc w) d) := by
  have time := ret.input_cost bd le_rfl
  have wide := loader_mono (w:=D.u.size+2*(w+2)+n+1) (m:=m)
    (Nat.size_le_size (max_le_max (h.end_le r) (le_refl z.pc)))
  have bound : y.time ≤ z.time + preparation (raw D a) (loader D b z.pc w) d :=
    time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ wide) _)
  have mem : y ∈ (LinftySVP.Algorithm.run P k z).support := by rw [ret.path];simp
  exact ⟨⟨k,Nat.le_of_add_le_add_left ((PublicCopy.live_ticks mem ret.live).trans bound),ret.path⟩,
    bound,ret.live⟩

structure Checked (D : Data m n) (a : D.Draw) (ok : D.Pass a)
    (P : Program) (z v : State) (j f c : ℕ) (d : Coeff n) (bill : ℕ) : Prop where
  trace : ∃ y k, Loaded D a ok P z y j f d k ∧ GroupCredit.Out D.c (z.pc+828) c bill y v
  pc : v.pc = if bill ≤ c then z.pc+828 else z.pc+822
  free : v.mem 234 = (fresh D a d f:ℤ)
  clean : Guest.Clean (fresh D a d f) v.mem
  save : ∀ i, 138 ≤ i → i < 200 → v.mem i = z.mem i
  prior : ∀ i, 256 < i → i < f → v.mem i = z.mem i

theorem inspect (r : Room D b step) (l : Layout D) (eq : D.C = Twice.prepare A t t₁ t₂)
    (bd : LabelMaterial.Bounds w D.C D.xs.get D.shift)
    (h : Store D a P s A t b step (d::ds) c x z.mem j f)
    (live : z.halted = false) (site : Guest.Placed P z.pc (program z.pc)) :
    ∃ v, Local P z v (preparation (raw D a) (inspectPrice D b z.pc w) d) ∧
      Checked D a h.accepted P z v j f c d (debit A t t₁ t₂ D.c D.shift D.v (raw D a) d) := by
  unfold program at site
  obtain ⟨y,k,ret,_⟩ := enter r l h live (Compile.placed_left site)
  have run := paid h r bd ret
  have more := Compile.placed_right site
  rw [GroupLoad.program_length,← ret.returnPC] at more
  have args := ret.visit.saved.caller
  have first : D.u + D.v + D.K a ≤ D.Q := h.accepted
  have hv := Nat.le_of_add_left_le (Nat.le_of_add_right_le first)
  have g := ret.visit.group
  rw [eq] at g
  obtain ⟨v,test,out⟩ := GroupCredit.join (z.pc+828) g
    ((args 132 (by decide) (by decide)).trans h.bank.rank)
    ((args 133 (by decide) (by decide)).trans h.bank.divisor)
    ((args 134 (by decide) (by decide)).trans h.bank.otherCount)
    ((args 135 (by decide) (by decide)).trans h.bank.credit)
    hv (D.fits a h.accepted) h.small ret.live more
  rw [ret.returnPC] at test
  have sum := run.join test
  have hi (i : ℕ) (lt : 256 < i) := out.frame i (by rw [Debit.mem_footprint];omega)
  refine ⟨v,?_,⟨y,k,ret,out⟩,?_,(out.frame 234 (by rw [Debit.mem_footprint];decide)).trans
    ret.visit.handoff.next,?_,?_,?_⟩
  · have le : preparation (raw D a) (loader D b z.pc w) d +
        GroupCredit.charge D.c (z.pc+828) (z.pc+779) n ≤
        preparation (raw D a) (inspectPrice D b z.pc w) d := by
      simp only [preparation,inspectPrice,Nat.mul_add]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _
    obtain ⟨k,limit,path⟩ := sum.run
    exact ⟨⟨k,limit.trans le,path⟩,sum.time.trans (Nat.add_le_add_left le _),sum.live⟩
  · rw [out.pc,ret.returnPC]
  · intro i big
    have source := ret.visit.frontier.2
    rw [ret.visit.handoff.next,Int.toNat_natCast] at source
    have le := (next h.accepted d f).1.trans big
    have := r.high.trans h.free
    exact (hi _ (by omega)).trans ((source _ big).trans (h.clean i le))
  · intro i left right
    exact (out.frame i (by rw [Debit.mem_footprint];omega)).trans (args i (by omega) right)
  · intro i left right
    exact (hi i left).trans (ret.visit.saved.prior i left right)

#print axioms program
#print axioms next
#print axioms paid
#print axioms inspect
end CVPRelease.GroupVisit
