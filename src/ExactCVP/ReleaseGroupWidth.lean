import ExactCVP.ReleaseGroupForward

/-! # A uniform bound for the live part of the 66-word caller save -/
namespace CVPRelease.GroupVisit
open LinftySVP.Algorithm (Program State Memory bits)
open GroupGate (Data Input)
open GroupState (Store Room)
open GroupEngine (Budget)
open Spec (Basis Coeff)
open Edge (TableAt RowAt Fits FitsTable)
open ScoreRAM (clearedX clearedV scoreWidth)

variable {m n : ℕ}

/-- The two block targets may be reversed, but the score uses the same
original target on both visits. The source bounds include signed data. -/
structure Source (D : Data m n) (A : Basis m n) (t t₁ t₂ : Fin m → ℚ)
    (s : State) (b : Budget) (target w : ℕ) : Prop where
  input : Input D s.mem
  clean : Guest.Clean D.p s.mem
  high : 265 ≤ D.rows ∧ 265 ≤ D.other ∧ 265 ≤ D.offset
  matrix : 265 ≤ D.matrix
  targetHigh : 265 ≤ target
  targetEnd : target+m ≤ D.p
  targetWord : s.mem 182 = (target:ℤ)
  targetData : RowAt s.mem target (clearedV A t)
  scale : D.C = Twice.prepare A t t₁ t₂
  positive : 0 < D.v
  fit : GroupBuild.Bounds w D.C D.xs.get D.ys.get D.shift
  scoreX : FitsTable b.width (clearedX A t)
  scoreV : Fits b.width (clearedV A t)
  room : w+2 ≤ b.width

def saveWidth (D : Data m n) (b : Budget) :=
  GroupBoot.width D + (D.p+b.growth).size + scoreWidth b.width m n + 1

variable {D : Data m n} {a : D.Draw} {A : Basis m n} {t t₁ t₂ : Fin m → ℚ}
    {s z q : State} {P : Program} {x : Option (Coeff n)} {b : Budget}
    {step j f c i target w bill : ℕ} {ds : List (Coeff n)} {d : Coeff n}

theorem Source.matrixAt (src : Source D A t t₁ t₂ s b target w) :
    TableAt s.mem D.matrix (clearedX A t) := by
  have d := src.input.resident.matrix
  rw [src.scale,Twice.prepare,Twice.inputDen_eq] at d
  exact d

theorem cacheWidth (src : Source D A t t₁ t₂ s b target w)
    (r : Room D b step) (h : Store D a P s A t b step ds c x z.mem j f) :
    bits (z.mem 183) ≤ saveWidth D b ∧ bits (z.mem 184) ≤ saveWidth D b ∧
      bits (z.mem 185) ≤ saveWidth D b := by
  cases x with
  | none =>
    obtain ⟨flag,row,key⟩ := h.result
    rw [flag,row,key]; exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  | some x =>
    obtain ⟨flag,p,word,_,stop,_,fit⟩ := h.result
    rw [flag,word,h.score x rfl]
    have size := Nat.size_le_size ((Nat.le_of_add_right_le stop).trans (h.end_le r))
    have score : bits (CVPBase.Distance.key A t x) ≤ scoreWidth b.width m n :=
      ScoreRAM.score_bits src.scoreX src.scoreV fit
    change 1 ≤ saveWidth D b ∧ p.size ≤ saveWidth D b ∧ _
    unfold saveWidth;omega

theorem word (src : Source D A t t₁ t₂ s b target w)
    (r : Room D b step) (h : Store D a P s A t b step ds c x z.mem j f)
    (lo : 165 ≤ i) (hi : i ≤ 188) : bits (z.mem i) ≤ saveWidth D b := by
  have l := src.input.layout
  have cap : GroupBoot.width D ≤ saveWidth D b := by unfold saveWidth;omega
  have enough : GroupCredit.width D.c n ≤ GroupBoot.width D :=
    (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  have small {i : ℕ} (le : i ≤ D.Q) : i.size ≤ saveWidth D b :=
    ((GroupCredit.bound le).trans enough).trans cap
  obtain ⟨hs,hd,hm,hz,ho,hb⟩ := GroupBoot.bases l h.accepted
  have hp := (Nat.size_le_size D.past.le).trans hb
  have old {x y : ℕ} (p : GroupBuild.Below D.p x y) : x.size ≤ saveWidth D b :=
    (Nat.size_le_size (Nat.le_of_add_right_le p.bound)).trans (hp.trans cap)
  have total : D.u + D.v + D.K a ≤ D.Q := h.accepted
  have hv := small (i:=D.v) (by omega)
  have hu := small (i:=D.u) (by omega)
  have he := small ((D.size a h.accepted).le.trans (D.fits a h.accepted))
  have ha : m.size ≤ GroupBoot.width D := (Setup.size_self m).trans (Nat.le_add_left ..)
  have hn : n.size ≤ GroupBoot.width D := (Setup.size_self n).trans
    ((show n ≤ GroupCredit.width D.c n from (Nat.le_add_left ..).trans (Nat.le_add_right ..)).trans enough)
  have hh : D.c.h.size ≤ GroupBoot.width D :=
    ((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans enough
  have tp := (Nat.size_le_size (Nat.le_of_add_right_le src.targetEnd)).trans hp
  have hf := (Nat.size_le_size (h.end_le r)).trans
    (show (D.p+b.growth).size ≤ saveWidth D b by unfold saveWidth;omega)
  obtain ⟨tag,row,key⟩ := cacheWidth src r h
  have p := h.bank
  interval_cases i
  · rw [p.ambient]; exact ha.trans cap
  · rw [p.count]; exact he
  · rw [p.sorted]; exact hs.trans cap
  · rw [p.descriptors]; exact hd.trans cap
  · rw [p.pairs]; exact hb.trans cap
  · rw [p.mid]; exact hm.trans cap
  · rw [p.diff]; exact hz.trans cap
  · rw [p.index]; exact small h.index
  · rw [p.free]; exact hf
  · rw [p.savedRank]; exact hn.trans cap
  · rw [p.coeff]; exact old l.rows
  · rw [p.other]; exact old l.other
  · rw [p.shift]; exact old l.shift
  · rw [p.second]; exact hv
  · rw [p.scored]; exact ho.trans cap
  · rw [p.first]; exact hu
  · rw [p.matrix]; exact old l.matrix
  · rw [h.target,src.targetWord]; exact tp.trans cap
  · exact tag
  · exact row
  · exact key
  · rw [p.remaining]; exact small h.left
  · rw [p.old]; exact hp.trans cap
  · rw [p.savedDivisor]; exact hh.trans cap

theorem Forward.width (go : Forward D a z q f c d bill)
    (src : Source D A t t₁ t₂ s b target w)
    (r : Room D b step) (h : Store D a P s A t b step ds c x z.mem j f) :
    ∀ i, 134 ≤ i → i < 200 → bits (q.mem i) ≤ saveWidth D b := by
  intro i lo hi
  have enough : GroupCredit.width D.c n ≤ GroupBoot.width D :=
    (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  have small {u : ℕ} (le : u ≤ D.Q) : u.size ≤ saveWidth D b :=
    ((GroupCredit.bound le).trans enough).trans (by unfold saveWidth;omega)
  by_cases clear : i ∈ GroupClear.vacant
  · rw [go.zero i clear];exact Nat.zero_le _
  rw [GroupClear.vacant_at] at clear
  rcases (show i = 134 ∨ i = 135 ∨ 165 ≤ i ∧ i ≤ 188 by omega) with rfl | rfl | mid
  · rw [go.other]
    exact small (Nat.le_of_add_left_le (Nat.le_of_add_right_le h.accepted))
  · rw [go.balance];exact small ((Nat.sub_le ..).trans h.small)
  · rw [go.keep i mid.1 mid.2];exact word src r h mid.1 mid.2

#print axioms Source.matrixAt
#print axioms cacheWidth
#print axioms word
#print axioms Forward.width
end CVPRelease.GroupVisit
