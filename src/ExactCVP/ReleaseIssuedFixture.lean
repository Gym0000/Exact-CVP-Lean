import ExactCVP.ReleaseIssuedAsk

/-! # A nonzero entry PC, adjacent buffers and arbitrary scratch contents -/

namespace CVPRelease.Issued

open LinftySVP.Algorithm (Memory Program State)
open LinftySVP.Algorithm.Structured (At)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open ShortBits (cap)
open Spec (svpBits)
open Simulation (Mark)
open CVPRelease.Flow (Exit)
open LinftySVP.Algorithm (execute)

namespace Boundary

open QueryRAM.Boundary (left right answer expected fixture sample signed_values signed_fields)
open Decode.Boundary (guest writer_trial Resident tagged stored)
open LinftySVP.Algorithm (init loadBits)

def host (ws : List ℤ) : Program :=
  [.halt, .halt, .halt] ++ program 3 (guest ws) ++ [.randBit 18, .halt]

/-- The signed rectangular fixture occupies 258 through 267, with the
field buffer immediately following. No decoder pointers are installed. -/
noncomputable def initial (old : ℕ → ℤ) : State :=
  let z : Memory := Finsupp.onFinset (Finset.range 282)
    (fun i => if i < 282 then old i else 0)
    (by intro i hi; rw [Finset.mem_range]; by_contra h; simp [h] at hi)
  { init (fixture ((z.update 222 (-7)).update 226 264)) with pc := 3, time := 43 }

theorem layout : Layout 258 264 268 282 3 2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    apart_disjoint (.inl (by decide)), apart_disjoint (.inl le_rfl)⟩

theorem entry (old : ℕ → ℤ) :
    Entry 258 264 268 282 6 (-7) left right (initial old).mem ∧
    (initial old).mem 18 = old 18 := by
  unfold initial
  dsimp only
  refine ⟨⟨(sample _).1,(sample _).2,?_,?_,?_⟩,?_⟩
  · change fixture _ 222 = -7
    simp [fixture, Finsupp.update_apply]
  · change fixture _ 226 = _
    simp [fixture, Finsupp.update_apply]
  · intro i hi
    change fixture _ i = 0
    unfold fixture
    dsimp only
    repeat rw [Finsupp.update_apply, ite_eq_right (by omega)]
    simp only [Finsupp.onFinset_apply, ite_eq_right (Nat.not_lt.mpr hi)]
  · change fixture _ 18 = old 18
    simp [fixture, Finsupp.update_apply]

def len := (svpBits answer).length
def d := dst 282 len

theorem long : 36 ≤ len := Rect.entry_count_le answer

theorem room : 9 ≤ cap len := by
  have large : 3 ≤ len := by have := long; omega
  exact Nat.mul_le_mul large large

/-- All checks refer to the same supported exit of the actual host. -/
structure Case (old : ℕ → ℤ) (ws : List ℤ) (y : Exit Mark) : Prop where
  issued : ∃ T μ, Run (host ws) (guest ws) (initial old) 258 264 268 282 6 (-7)
    left right answer T μ ∧ y ∈ μ.support
  words : Resident 0 ws y.value.guest.mem
  saved : y.state.mem 16 = -7 ∧ y.state.mem 17 = 264 ∧ y.state.mem 18 = old 18
  fields : WordsAt y.state.mem 268 expected
  wire : ∀ i ≤ len, y.state.mem (282+i) = loadBits (svpBits answer) i
  clean : Guest.Clean (frontier 282 len) y.state.mem
  live : y.state.halted = false
  next : (host ws)[y.state.pc]? = some (.randBit 18)

theorem execute_case (old : ℕ → ℤ) (ws : List ℤ) :
    ∃ y, Case old ws y := by
  obtain ⟨T,trial,res⟩ := writer_trial (svpBits answer) ws
  have bounds := trial.1
  rw [← signed_values] at bounds
  have pos : (0 : ℤ) < 6 := by decide
  have pl : At (host ws) (initial old).pc (program (initial old).pc (guest ws)) :=
    embedded [.halt, .halt, .halt] (guest ws) [.randBit 18, .halt]
  obtain ⟨μ,h⟩ := total layout (entry old).1 pos (QueryRAM.rational_rep left pos)
    (by decide) (by rw [signed_values]; exact le_trans (by decide) long) rfl le_rfl pl bounds
  rw [signed_values] at h
  obtain ⟨y,hy⟩ := μ.support_nonempty
  have ret := h.retained hy
  have mem : Simulation.result y ∈ (execute (guest ws) (svpBits answer) (T+1)).support := by
    rw [← h.exactLaw]
    exact (PMF.mem_support_map_iff ..).mpr ⟨y,hy,rfl⟩
  obtain ⟨_,_,pc,live,_⟩ := h.exit hy
  refine ⟨y,⟨T,μ,h,hy⟩,res _ mem,⟨ret.factor,ret.matrix,?_⟩,?_,ret.encoded.loaded,
    ret.clean,live,?_⟩
  · apply Eq.trans (h.frame hy 18 ?_) (entry old).2
    rw [mem_writes,QueryRAM.wire_mem,mem_changes,dst,out]
    omega
  · rw [← signed_fields]
    exact ret.encoded.output.fields
  · let head : Program := [.halt, .halt, .halt] ++ program 3 (guest ws)
    have eq : y.state.pc = head.length := by
      rw [pc, show head.length = 3 + (program 3 (guest ws)).length from List.length_append]
      rfl
    change (head ++ [.randBit 18, .halt])[y.state.pc]? = _
    rw [eq, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl

variable {old : ℕ → ℤ} {bs tail : List Bool} {y : Exit Mark}
  {fs : List CVPBase.Encoding.Signed}

theorem Case.parsed (c : Case old (tagged (true :: bs)) y)
    (fits : (true :: bs).length ≤ 9) (fr : Parse.Framing bs fs tail) :
    Decode.Result 2 (cap len) (out 282 len) d y.value.guest.mem fs tail y.state.mem := by
  obtain ⟨_,_,h,hy⟩ := c.issued
  obtain ⟨_,_,gs,rest,_,_,_,_,_,_,_,_,_,res⟩ := h.suffix hy
  have split := res.parsed.split
  have same := Decode.stream_eq (stored c.words) (fits.trans room)
  unfold len at same
  rw [same] at split
  obtain ⟨rfl,rfl⟩ := split.unique fr
  exact res

#print axioms host
#print axioms execute_case
#print axioms Case.parsed

end Boundary

end CVPRelease.Issued
