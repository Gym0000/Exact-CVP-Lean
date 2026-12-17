import ExactCVP.ReleaseReduced

/-! # Selecting the small or large search and returning to a common transport -/
namespace CVPRelease.SearchFork
open LinftySVP.Algorithm (Program State WellFormed addressBits)
open LinftySVP.Algorithm.Structured (testState testState_pc)
open CVP.Parameters (Schedule)
open Spec (Basis Coeff cvpBits)
open FlagImage (Local Budget Stage)
open Greedy (replay Tapes)
open CVPBase (LLLState)

structure Arms where
  tiny : ℕ → Program
  large : Schedule → Program → Program → ℕ → Program

variable (r : Arms)

def largePC (pc : ℕ) := pc+1+(r.tiny (pc+1)).length+1
def finish (c : Schedule) (S Z : Program) (pc : ℕ) :=
  largePC r pc + (r.large c S Z (largePC r pc)).length

def code (c : Schedule) (S Z : Program) (pc : ℕ) : Program :=
  [.jmpPos 249 (largePC r pc)] ++ (r.tiny (pc+1) ++
    ([.jmpPos 204 (finish r c S Z pc)] ++ r.large c S Z (largePC r pc)))

theorem code_end (c : Schedule) (S Z : Program) (pc : ℕ) :
    pc+(code r c S Z pc).length = finish r c S Z pc := by
  simp only [code,List.length_append,List.length_cons,List.length_nil,finish,largePC]
  omega

structure Sites (H : Program) (c : Schedule) (S Z : Program) (pc : ℕ) : Prop where
  test : H[pc]? = some (.jmpPos 249 (largePC r pc))
  small : Guest.Placed H (pc+1) (r.tiny (pc+1))
  jump : H[pc+1+(r.tiny (pc+1)).length]? = some (.jmpPos 204 (finish r c S Z pc))
  big : Guest.Placed H (largePC r pc) (r.large c S Z (largePC r pc))

variable {r} {m n pc F : ℕ} {H S Z : Program} {c : Schedule} {s t : State}
  {A : Basis m n} {y : Fin m → ℚ} {x : Tapes n} {b : Budget}

theorem sites (pl : Guest.Placed H pc (code r c S Z pc)) : Sites r H c S Z pc := by
  unfold code at pl
  have rest := Compile.placed_right pl
  have late := Compile.placed_right rest
  exact ⟨Compile.placed_left pl 0 (by simp),Compile.placed_left rest,
    Compile.placed_left late 0 (by simp),Compile.placed_right late⟩

/-- The register values consumed by the common transport. The witness for
the vector is an actual row in high memory. -/
structure Output (L F : ℕ) (U : Tiny.Change n) (v : Coeff n) (s : State) : Prop where
  live : s.halted = false
  well : WellFormed s
  place : ∃ u src dst : ℕ, 258 ≤ u ∧ 258 ≤ src ∧ u+n*n ≤ dst ∧ src+n ≤ dst ∧ dst.size ≤ F ∧
    s.mem 240 = (n:ℤ) ∧ s.mem 242 = (L:ℤ) ∧ s.mem 245 = (u:ℤ) ∧
    s.mem 202 = (src:ℤ) ∧ s.mem 204 = (dst:ℤ) ∧
    Edge.TableAt s.mem u U ∧ Edge.RowAt s.mem src v

structure Input (b : Budget) (c : Schedule) (A : Basis m n) (y : Fin m → ℚ)
    (x : Tapes n) (s : State) : Prop where
  live : s.halted = false
  well : WellFormed s
  stored : ∃ a, FlagImage.resident c A y x n a s ∧
    a.free ≤ FlagImage.reached b.grow n (cvpBits A y).length n

def testPrice (r : Arms) (pc : ℕ) := 10+addressBits (largePC r pc)
def skipPrice (r : Arms) (c : Schedule) (S Z : Program) (pc F : ℕ) :=
  9+addressBits (finish r c S Z pc)+F

theorem enter (entry : Input b c A y x s) (loc : Sites r H c S Z pc) (atPC : s.pc = pc) :
    ∃ z, Local H s z (testPrice r pc) ∧ Input b c A y x z ∧
      z.pc = if Regime.main c n then largePC r pc else pc+1 := by
  obtain ⟨a,d,room⟩ := entry.stored
  have header := d.header
  have path : Clear.Path H s (testState 249 (largePC r pc) s) 1
      (9+addressBits (largePC r pc)+addressBits (Regime.main c n).toNat) ∅ :=
    Clear.Path.jump entry.live (by rw [atPC]; exact loc.test) header.main
  have size : addressBits (Regime.main c n).toNat ≤ 1 := by cases Regime.main c n <;> decide
  have step : Local H s _ (testPrice r pc) :=
    ⟨⟨1,by unfold testPrice; omega,path.run_eq⟩,
      by rw [path.time]; unfold testPrice; omega,path.live⟩
  refine ⟨_,step,⟨path.live,step.well entry.well,⟨a,d,room⟩⟩,?_⟩
  rw [testState_pc,header.main,atPC]
  cases Regime.main c n <;> simp

/-- The skip instruction tests the genuine, necessarily positive destination
pointer. It has its own log charge even for a rank-zero answer. -/
theorem skip {L : ℕ} {U : Tiny.Change n} {v : Coeff n} (out : Output L F U v t)
    (loc : Sites r H c S Z pc) (atPC : t.pc = pc+1+(r.tiny (pc+1)).length) :
    ∃ z, Local H t z (skipPrice r c S Z pc F) ∧ Output L F U v z ∧
      z.pc = finish r c S Z pc := by
  obtain ⟨u,src,dst,low,high,below,fits,bound,_,_,_,_,ptr,_⟩ := out.place
  have path : Clear.Path H t (testState 204 (finish r c S Z pc) t) 1
      (9+addressBits (finish r c S Z pc)+addressBits dst) ∅ :=
    Clear.Path.jump out.live (by rw [atPC]; exact loc.jump) ptr
  have fee : addressBits dst ≤ F := bound
  have step : Local H t _ (skipPrice r c S Z pc F) :=
    ⟨⟨1,by unfold skipPrice; omega,path.run_eq⟩,
      by rw [path.time]; unfold skipPrice; omega,path.live⟩
  refine ⟨_,step,⟨path.live,step.well out.well,out.place⟩,?_⟩
  rw [testState_pc,ptr,ite_eq_left (by omega)]

#print axioms code
#print axioms sites
#print axioms enter
#print axioms skip
end CVPRelease.SearchFork
