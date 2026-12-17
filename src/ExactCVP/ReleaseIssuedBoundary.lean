import ExactCVP.ReleaseIssuedFixture

/-! # Physical acceptance, truncation, wrong rank and invalid header tests -/

namespace CVPRelease.Issued.Boundary

open CVPBase.Encoding (Signed Truncated)
open Decode.Boundary (tagged redundant)
open QueryRAM.Boundary (right)
open ShortBits (cap)
open CVPRelease.Flow (Exit)
open Simulation (Mark)

variable {old : ℕ → ℤ} {ws : List ℤ} {y : Exit Mark}

/-- Every rejected case checks the same absence observed by the caller. -/
theorem Case.none (c : Case old ws y) (no : y.state.mem 2 = 0) :
    Decode.observe 2 d y.state.mem = none ∧ Decode.reply 2 (cap len) y.value.guest.mem = none := by
  obtain ⟨_,_,h,hy⟩ := c.issued
  exact ⟨by simp [Decode.observe, no], (h.observed hy).2.1.mp no⟩

/-- Redundant leading zero on minus one, followed by negative zero.
Both cells are available in the matrix-vector input format. -/
theorem noncanonical (old : ℕ → ℤ) :
    ∃ y, Case old (tagged (true :: redundant)) y ∧ y.state.mem 2 = 1 ∧
      y.state.mem 11 = 2 ∧ y.state.mem d = -1 ∧ y.state.mem (d+1) = 0 ∧
      Decode.observe 2 d y.state.mem = some ![-1,0] ∧
      ∃ w, MatVec.Inputs 264 d w right ![-1,0] y.state.mem := by
  let records : List Signed := [⟨[false,true],true⟩,⟨[],true⟩]
  have fr : Parse.Framing redundant records [] := ⟨rfl, Or.inl rfl⟩
  obtain ⟨y,c⟩ := execute_case old (tagged (true :: redundant))
  have res := c.parsed (by decide) fr
  have first : y.state.mem d = -1 := (res.parsed.field 0 (by decide)).1
  have second : y.state.mem (d+1) = 0 := (res.parsed.field 1 (by decide)).1
  have yes : y.state.mem 2 = 1 := res.flag
  have eq : Decode.observe 2 d y.state.mem = some ![-1,0] := by
    rw [Decode.observe, ite_eq_left yes]
    congr 1
    funext i
    fin_cases i
    · exact first
    · exact second
  obtain ⟨_,_,h,hy⟩ := c.issued
  exact ⟨y,c,yes,res.parsed.count,first,second,eq,_,(h.matVec hy eq).1⟩

/-- Two zero fields are actually committed, then a missing sign rejects
the reply even though the field count coincides with the expected rank. -/
theorem truncated (old : ℕ → ℤ) :
    let ws := tagged [true,false,false,false,true,false]
    ∃ y, Case old ws y ∧ y.state.mem 11 = 2 ∧ y.state.mem 9 = 0 ∧
      y.state.mem 2 = 0 ∧ Decode.observe 2 d y.state.mem = none ∧
      y.state.mem (d+2) = 0 ∧ Decode.Stored (host ws) (initial old) y.ticks (d+1) 0 := by
  intro ws
  let records : List Signed := [⟨[],false⟩,⟨[],true⟩]
  have short : Truncated [false] := ⟨by simp,0,[false],rfl,by simp,by simp⟩
  have fr : Parse.Framing [false,false,false,true,false] records [false] := ⟨rfl,Or.inr short⟩
  obtain ⟨y,c⟩ := execute_case old ws
  have res := c.parsed (by decide) fr
  have no : y.state.mem 2 = 0 := res.flag
  have count : y.state.mem 11 = 2 := res.parsed.count
  obtain ⟨_,_,h,hy⟩ := c.issued
  refine ⟨y,c,count,res.parsed.flag,no,(c.none no).1,
    (h.retained hy).suffix 2 (by rw [count]; decide) (lt_of_lt_of_le (by decide) room),?_⟩
  obtain ⟨j,lt,t,ht,live,fetch,ptr,word,_⟩ := h.store_on_path hy 1 (by rw [count]; decide)
  exact ⟨j,lt,t,ht,live,fetch,ptr,word.trans (res.parsed.field 1 (by decide)).1⟩

/-- Correctly framed single coordinate for a two-column query. -/
theorem wrongRank (old : ℕ → ℤ) :
    ∃ y, Case old (tagged [true,false,false]) y ∧ y.state.mem 11 = 1 ∧
      y.state.mem 9 = 1 ∧ y.state.mem 2 = 0 ∧ Decode.observe 2 d y.state.mem = none := by
  have fr : Parse.Framing [false,false] [⟨[],false⟩] [] := ⟨rfl,Or.inl rfl⟩
  obtain ⟨y,c⟩ := execute_case old (tagged [true,false,false])
  have res := c.parsed (by decide) fr
  exact ⟨y,c,res.parsed.count,res.parsed.flag,res.flag,(c.none res.flag).1⟩

/-- Both negative lengths and the first length exceeding the full capacity
are rejected before any coefficient is written. -/
theorem badHeader (old : ℕ → ℤ) (z : ℤ) (bad : z ≤ 0 ∨ (cap len : ℤ) < z) :
    ∃ y, Case old [z] y ∧ y.state.mem 225 = 0 ∧ y.state.mem 2 = 0 ∧
      y.state.mem 11 = 0 ∧ Decode.observe 2 d y.state.mem = none ∧
      ∀ i < cap len, y.state.mem (d+i) = 0 := by
  obtain ⟨y,c⟩ := execute_case old [z]
  have head : y.value.guest.mem 0 = z := c.words 0 (by simp)
  have no : Decode.marked (cap len) y.value.guest.mem ≠ true := by
    intro ok
    rw [Decode.marked, decide_eq_true_eq, head] at ok
    omega
  obtain ⟨_,_,h,hy⟩ := c.issued
  have kept := h.retained hy
  have off : y.state.mem 225 = 0 ∧ y.state.mem 2 = 0 ∧ y.state.mem 11 = 0 := by
    obtain ⟨_,_,_,_,_,call,rfl⟩ := h.linked
    obtain ⟨t,ht,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    obtain ⟨_,_,res⟩ := (call.valid t ht).result
    have neg := mt res.gate.mp no
    obtain ⟨_,_,link⟩ := call.linked
    obtain ⟨_,_,_,_,_,_,ret,_⟩ := link t ht
    have bit : Tags.IsBit (t.state.mem 225) := by
      rw [ret.frame 225 (by rw [Parse.Dynamic.mem_domain]; have := ret.source.layout.dst; omega)]
      exact ret.source.bit
    have eq : t.state.mem 225 = 0 := bit.resolve_right neg
    have fail := call.failed_gate ht eq
    exact ⟨eq,fail.1,fail.2.1⟩
  exact ⟨y,c,off.1,off.2.1,off.2.2,(c.none off.2.1).1,
    fun i hi => kept.suffix i (by rw [off.2.2]; simp) hi⟩

#print axioms noncanonical
#print axioms truncated
#print axioms wrongRank
#print axioms badHeader

end CVPRelease.Issued.Boundary
