import ExactCVP.ReleaseShortestRAMLog

/-! Returning and placed contracts. All costs in this file cover the consumer
only. The caller pays separately for generating and decoding the tape. -/

namespace CVPRelease.ShortestRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog)
open ScoreRAM

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open SVPBoost (Tape)
open Spec (Basis)

variable {W : Window} {s : LinftySVP.Algorithm.Memory} {m n p q a out w H L : ℕ} {e : ℚ}
  {X : IntTable m n} {xs : Tape n} {Q : Basis m n}
  {P : LinftySVP.Algorithm.Program} {x : LinftySVP.Algorithm.State}

/-- Returning contract with an explicit bound for use in a larger window.
Every prefix is covered by the same footprint, including both loop transfers. -/
theorem contract (pos : 0 < n) (clear : Cleared Q X e) (full : LinearIndependent ℚ Q.col)
    (h : Input p q a out X xs s) (buf : Buffers W p q a out m n xs.length)
    (hw : measured s p q a m n xs.length ≤ w)
    (wide : scoreWidth w m n + 1 ≤ (W.env 0).width) :
    Runs W text s (ticks m n xs.length) (writes a out n xs.length) (fun y =>
      Result p q a out w Q X e pos xs y ∧ SameOutside (writes a out n xs.length) s y) ∧
    PrefixIn text s (ticks m n xs.length) (writes a out n xs.length) ∧
    Observed text s (accessLog p q a out X pos xs) ∧
    ticks m n xs.length ≤ budget m n xs.length := by
  obtain ⟨_,path,res⟩ := exact_result pos clear full h buf hw wide
  exact ⟨path.runs ⟨res,path.frame⟩,path.writes,path.accesses,rate ..⟩

/-- Independent of surrounding code, including later instructions that may
modify the same cells after this fragment has returned. -/
theorem placed (pos : 0 < n) (clear : Cleared Q X e) (full : LinearIndependent ℚ Q.col)
    (h : Input p q a out X xs x.mem) (buf : Buffers W p q a out m n xs.length)
    (hw : measured x.mem p q a m n xs.length ≤ w)
    (wide : scoreWidth w m n + 1 ≤ (W.env 0).width)
    (live : x.halted = false) (code : At P x.pc (program x.pc)) (limit : x.pc+87 ≤ L) :
    ∃ y : LinftySVP.Algorithm.State, y.pc = x.pc+87 ∧ y.halted = false ∧ Result p q a out w Q X e pos xs y.mem ∧
      Span W L P x y (ticks m n xs.length) ∧
      y.time ≤ x.time + W.unit L * ticks m n xs.length ∧
      WritePrefix P x (ticks m n xs.length) (writes a out n xs.length) ∧
      SameOutside (writes a out n xs.length) x.mem y.mem ∧
      (∀ j ≤ ticks m n xs.length, ∀ z ∈ (LinftySVP.Algorithm.run P j x).support,
        SameOutside (writes a out n xs.length) x.mem z.mem) ∧
      Chunks.Follows P x (accessLog p q a out X pos xs) := by
  obtain ⟨_,path,res⟩ := exact_result pos clear full h buf hw wide
  obtain ⟨y,pc,alive,result,span,time,pre,fr⟩ :=
    path.placed (post := Result p q a out w Q X e pos xs) res P x rfl live code L limit
  have last : y ∈ (LinftySVP.Algorithm.run P (ticks m n xs.length) x).support := by rw [span.run]; simp
  exact ⟨y,pc,alive,result,span,time,pre,fr _ le_rfl _ last,fr,path.accesses _ _ rfl live code⟩

/-- At exact memory and code endpoints, the time bound is a polynomial
in dimensions, payload width and the bit lengths of the endpoints. -/
def charge (H L w m n k : ℕ) := tickPrice H L w m n * budget m n k

theorem charge_eq (H L w m n k : ℕ) :
    charge H L w m n k =
      (1 + 3*(max H L).size + (4*w + 2*n.size + m.size + (max H L).size + 6)^2) *
        (48*((n+k+1)*(m+1)*(n+1))) := rfl

/-- The smallest common exclusive endpoint of the four buffers. -/
def endAddr (p q a out m n k : ℕ) :=
  max (max (p+m*n) (q+m)) (max (a+(n+k)*n) (out+(n+k)))

def arena (s : LinftySVP.Algorithm.Memory) (p q a out m n k : ℕ) :=
  window (endAddr p q a out m n k) (measured s p q a m n k) m n

theorem Buffers.tighten (buf : Buffers W p q a out m n xs.length) (s : LinftySVP.Algorithm.Memory) :
    Buffers (arena s p q a out m n xs.length) p q a out m n xs.length := by
  refine ⟨⟨buf.xHigh,buf.vHigh,buf.zHigh,buf.outHigh,?_,?_,?_,?_,
    buf.xFree,buf.vFree,buf.zFree⟩,buf.matrix,buf.target⟩
  all_goals simp only [arena,window,endAddr]; omega

/-- The host supplies no bit cap or cost witness. Widths are computed
from the entry memory in the theorem, with no width register in the text. -/
theorem from_memory (pos : 0 < n) (clear : Cleared Q X e) (full : LinearIndependent ℚ Q.col)
    (h : Input p q a out X xs x.mem) (buf : Buffers W p q a out m n xs.length)
    (live : x.halted = false) (code : At P x.pc (program x.pc)) :
    let w := measured x.mem p q a m n xs.length
    let H := endAddr p q a out m n xs.length
    ∃ y, Returned H (x.pc+87) w m n P x y 87 (ticks m n xs.length) (budget m n xs.length)
        (writes a out n xs.length) ∧
      Result p q a out w Q X e pos xs y.mem ∧
      SameOutside (writes a out n xs.length) x.mem y.mem ∧
      y.time ≤ x.time + charge H (x.pc+87) w m n xs.length ∧
      Chunks.Follows P x (accessLog p q a out X pos xs) := by
  intro w H
  obtain ⟨y,pc,alive,res,span,time,pre,frame,all,obs⟩ :=
    placed pos clear full h (buf.tighten _) le_rfl (window_fits ..) live code le_rfl
  have rate' := rate m n xs.length
  have time' : y.time ≤ x.time + charge H (x.pc+87) w m n xs.length := by
    rw [charge, ← window_price]
    exact time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ rate') _)
  refine ⟨y,⟨span.run,pc,alive,rate',?_,time',pre,all⟩,res,frame,time',obs⟩
  rw [← window_width]
  exact span.prefix

#print axioms contract
#print axioms placed
#print axioms charge_eq
#print axioms from_memory

end CVPRelease.ShortestRAM
