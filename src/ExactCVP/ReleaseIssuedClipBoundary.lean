import ExactCVP.ReleaseIssuedClipFixture

/-! # Guest spelling, normalization, equality at the cut and malformed replies -/

namespace CVPRelease.IssuedClip.Boundary

open LinftySVP.Algorithm (run)
open CVPBase.Encoding (Signed Truncated)
open QueryRAM.Boundary (left)
open Decode.Boundary (tagged redundant stored)
open CVPRelease.Flow (Exit)
open Simulation (Mark)
open Spec (Coeff)
open ShortBits (cap)

variable {old : ℕ → ℤ} {ws : List ℤ} {u : ℕ} {v : Exit (Coeff 2)} {y : Exit Mark}

theorem Case.reply (h : Case old u ws y v) :
    Issued.read 2 y.state.mem = Decode.reply 2 (cap (length call)) y.value.guest.mem ∧
    Issued.read 2 v.state.mem = Issued.read 2 y.state.mem := by
  obtain ⟨_,_,_,r,hy,_⟩ := h.coupled
  exact ⟨(r.issued.read_eq hy).trans (r.issued.observed hy).1, r.reply_eq hy h.visit⟩

theorem decoded : call.decode ![-1,0] = ![-4,-2] := by
  funext i
  fin_cases i <;> decide

theorem score : ScoreRAM.score left 0 ![-4,-2] = 144 := by
  norm_num [ScoreRAM.score, ScoreRAM.square, ScoreRAM.dot, Fin.sum_univ_succ, left]

theorem scaled : ClipRAM.Scaled basis left 6 :=
  ⟨by decide,QueryRAM.rational_rep left (by decide)⟩

/-- The guest spells minus one with a redundant high zero and supplies
negative zero in the second field. The raw visit is before the overwrite. -/
theorem noncanonical (old : ℕ → ℤ) (u : ℕ) :
    let ws := tagged (true :: redundant)
    ∃ y v, Case old u ws y v ∧ Issued.read 2 v.state.mem = some ![-1,0] ∧
      (∃ j a, run (host ws) j y.state = PMF.pure a ∧ a.mem 285 = -4 ∧ a.mem 286 = -2) ∧
      v.state.mem 220 = 144 ∧ v.state.mem 221 = ClipRAM.threshold 6 u ∧
      v.value = if 144 ≤ ClipRAM.threshold 6 u then ![-4,-2] else 0 := by
  intro ws
  obtain ⟨y,v,h⟩ := execute_case old u ws
  let fields : List Signed := [⟨[false,true],true⟩,⟨[],true⟩]
  have yes : Issued.read 2 y.state.mem = some ![-1,0] := by
    rw [h.reply.1]
    exact (Decode.reply_some_iff (by decide : 0 < 2)).mpr
      ⟨fields,stored h.words,Issued.Boundary.room,by decide⟩
  obtain ⟨_,_,path⟩ := h.visit.path
  obtain ⟨t,a,k,_,copy,_,_,law,_,_,row,_,_⟩ := path.split
  have raw : (NetTape.Plan.ask call).finish (Issued.read 2 y.state.mem) = ![-4,-2] := by
    rw [yes]
    exact decoded
  rw [raw] at row
  have sc := path.result.score
  rw [raw,score] at sc
  refine ⟨y,v,h,h.reply.2.trans yes,⟨13+k,a,(copy.resume k).trans law,row 0,row 1⟩,
    sc,path.result.init.limit,?_⟩
  rw [h.visit.answer,value,raw,scaled.clip_eq,score]

/-- At equality the live continuation sees both signed words unchanged. -/
theorem equality (old : ℕ → ℤ) :
    ∃ y v, Case old 1 (tagged (true :: redundant)) y v ∧ v.state.mem 220 = 144 ∧
      v.state.mem 221 = 144 ∧ v.state.mem 285 = -4 ∧ v.state.mem 286 = -2 := by
  obtain ⟨y,v,h,_,_,sc,lim,answer⟩ := noncanonical old 1
  rw [ite_eq_left (by decide : 144 ≤ ClipRAM.threshold 6 1)] at answer
  have out := h.result
  rw [answer] at out
  exact ⟨y,v,h,sc,lim.trans (by decide),out 0,out 1⟩

/-- With the smaller cut the same nonzero raw output is physically erased. -/
theorem outside (old : ℕ → ℤ) :
    let ws := tagged (true :: redundant)
    ∃ y v, Case old 0 ws y v ∧ Issued.read 2 v.state.mem = some ![-1,0] ∧
      (∃ j a, run (host ws) j y.state = PMF.pure a ∧ a.mem 285 = -4 ∧ a.mem 286 = -2) ∧
      v.state.mem 220 = 144 ∧ v.state.mem 221 = 36 ∧ v.state.mem 285 = 0 ∧ v.state.mem 286 = 0 := by
  obtain ⟨y,v,h,yes,raw,sc,lim,answer⟩ := noncanonical old 0
  rw [ite_eq_right (by decide : ¬144 ≤ ClipRAM.threshold 6 0)] at answer
  have out := h.result
  rw [answer] at out
  exact ⟨y,v,h,yes,raw,sc,lim.trans (by decide),out 0,out 1⟩

theorem Case.failed (h : Case old u ws y v)
    (bad : Decode.reply 2 (cap (length call)) y.value.guest.mem = none) :
    v.state.mem 2 = 0 ∧ v.state.mem 216 = 0 ∧ v.state.mem 285 = 0 ∧ v.state.mem 286 = 0 := by
  obtain ⟨_,_,_,r,hy,_⟩ := h.coupled
  obtain ⟨off,flag,_,row,_⟩ := r.malformed hy h.visit bad
  exact ⟨off,flag,row 0,row 1⟩

/-- Two complete fields followed by an incomplete sign. Reject even though
the physical commit count equals the expected rank. -/
theorem truncated (old : ℕ → ℤ) (u : ℕ) :
    let ws := tagged [true,false,false,false,true,false]
    ∃ y v, Case old u ws y v ∧ v.state.mem 11 = 2 ∧
      v.state.mem 2 = 0 ∧ v.state.mem 216 = 0 ∧ v.state.mem 285 = 0 ∧ v.state.mem 286 = 0 := by
  intro ws
  obtain ⟨y,v,h⟩ := execute_case old u ws
  let fields : List Signed := [⟨[],false⟩,⟨[],true⟩]
  have short : Truncated [false] := ⟨by simp,0,[false],rfl,by simp,by simp⟩
  have fr : Parse.Framing (Decode.stream (cap (length call)) y.value.guest.mem) fields [false] := by
    rw [Decode.stream_eq (cap := cap (length call)) (stored h.words) (le_trans (by decide) Issued.Boundary.room)]
    exact ⟨rfl,Or.inr short⟩
  have bad : Decode.reply 2 (cap (length call)) y.value.guest.mem = none := by
    rw [Decode.reply_framed 2 fr,ite_eq_right (by simp)]
  obtain ⟨_,_,_,r,hy,_⟩ := h.coupled
  obtain ⟨_,_,gs,tail,_,_,_,_,_,_,_,_,_,res⟩ := r.issued.suffix hy
  obtain ⟨rfl,rfl⟩ := res.parsed.split.unique fr
  obtain ⟨_,_,path⟩ := h.visit.path
  exact ⟨y,v,h,(layout.registers path.paid.frame 11 (by decide)).trans res.parsed.count,h.failed bad⟩

theorem wrongRank (old : ℕ → ℤ) (u : ℕ) :
    ∃ y v, Case old u (tagged [true,false,false]) y v ∧
      v.state.mem 2 = 0 ∧ v.state.mem 216 = 0 ∧ v.state.mem 285 = 0 ∧ v.state.mem 286 = 0 := by
  obtain ⟨y,v,h⟩ := execute_case old u (tagged [true,false,false])
  have fr : Parse.Framing (Decode.stream (cap (length call)) y.value.guest.mem)
      [⟨[],false⟩] [] := by
    rw [Decode.stream_eq (cap := cap (length call)) (stored h.words) (le_trans (by decide) Issued.Boundary.room)]
    exact ⟨rfl,Or.inl rfl⟩
  refine ⟨y,v,h,h.failed ?_⟩
  rw [Decode.reply_framed 2 fr,ite_eq_right (by simp)]

theorem badHeader (old : ℕ → ℤ) (u : ℕ) (a : ℤ) (bad : a ≤ 0 ∨ (cap (length call) : ℤ) < a) :
    ∃ y v, Case old u [a] y v ∧ v.state.mem 2 = 0 ∧ v.state.mem 216 = 0 ∧
      v.state.mem 285 = 0 ∧ v.state.mem 286 = 0 := by
  obtain ⟨y,v,h⟩ := execute_case old u [a]
  have head : y.value.guest.mem 0 = a := h.words 0 (by simp)
  have off : Decode.marked (cap (length call)) y.value.guest.mem ≠ true := by
    intro ok
    rw [Decode.marked,decide_eq_true_eq,head] at ok
    omega
  refine ⟨y,v,h,h.failed ?_⟩
  rw [Decode.reply,Decode.stream,ite_eq_right off]
  rfl

end CVPRelease.IssuedClip.Boundary
