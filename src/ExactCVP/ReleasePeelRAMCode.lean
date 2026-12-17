import ExactCVP.ReleaseLayerInit
import ExactCVP.ReleaseRouteSuffix

/-! # A fixed countdown and its two call sites

The counters and pointers come from completed passes. Only the loop test
decides whether to peel another digit. In particular an empty table does
not skip the remaining levels.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.PeelRAM
open LayerInit (Source Valid nextSource)


/-- Install the next header without touching the retained matrix or quota. -/
def advanceOps : Ops :=
  [.const r[20] 1, .sub r[102] r[102] r[20], .const r[20] 0,
   .add r[103] r[212] r[20], .add r[104] r[110] r[20],
   .add r[106] r[111] r[20], .add r[113] r[115] r[20]]

/-- The root has its own working copy of the quota. -/
def quotaOps : Ops := [.const r[204] 0, .add r[204] r[116] r[204]]

def body : Text := .seq LayerInit.withMiddle (block advanceOps)
def loop : Text := .whilePos r[102] body
def finish : Text := .seq (block quotaOps) LayerInit.withRoot
def program : Text := .seq loop finish
def code (pc : ℕ) : Image := fragment ctl (lowered program) pc

theorem body_size : (lowered body).size = 468 := rfl
theorem loop_size : (lowered loop).size = 473 := rfl
theorem finish_size : (lowered finish).size = 471 := rfl
theorem program_size : (lowered program).size = 944 := rfl

theorem length (pc : ℕ) : (code pc).length = 944 := by
  rw [code,LinftySVP.Algorithm.Structured.fragment_length,program_size]

theorem body_clean : coinFree (lowered body) = true :=
  coinFree_seq LayerInit.withMiddle_clean (b := block advanceOps) rfl

theorem loop_clean : coinFree (lowered loop) = true := body_clean

theorem finish_clean : coinFree (lowered finish) = true :=
  coinFree_seq (a := block quotaOps) rfl LayerInit.withRoot_clean

theorem program_clean : coinFree (lowered program) = true := coinFree_seq loop_clean finish_clean

/-- No scratch or output word is part of the input. -/
structure Entry (a : Source) (B : ℕ) (m : Mem) : Prop where
  input : LayerInit.Input a m
  total : m 116 = (B : ℤ)

/-- The mathematical list indexed by physical occurrence, including repeated rows. -/
def rows (a : Source) : List (Peel.Row a.n) := List.ofFn fun i => (a.R i, a.X i)

noncomputable def answer (a : Source) (B : ℕ) :=
  Peel.go a.M (Shear.order a.d a.m) a.N B a.j (rows a)

/-- A specification of the successive tables. No such list is passed to the machine. -/
noncomputable def descend (a : Source) : ℕ → Source
  | 0 => a
  | k+1 => descend (nextSource a) k

noncomputable def bottom (a : Source) := descend a a.j
noncomputable def dest (a : Source) (B : ℕ) := ((bottom a).top B).newX
noncomputable def routes (a : Source) (B : ℕ) := ((bottom a).top B).newR
noncomputable def firstFree (a : Source) (B : ℕ) := ((bottom a).topWindow B).hi

variable {a : Source} {k B : ℕ}

theorem next_level (a : Source) : (nextSource a).j = a.j - 1 := rfl
theorem next_ptr (a : Source) : (nextSource a).p = a.p+a.n+a.u*(a.n+10) :=
  a.middle_cells

theorem next_rows (a : Source) :
    rows (nextSource a) =
      Peel.step a.M (Shear.order a.d a.m) (rows a).get a.N a.j :=
  (LayerJoin.next_order a.table a.mid a.N).trans (LayerJoin.next_list a.table a.N).symm

theorem bottom_zero (h : a.j = 0) : bottom a = a := by rw [bottom,h,descend]

theorem bottom_step (h : a.j = k+1) : bottom a = bottom (nextSource a) := by
  rw [bottom,bottom,next_level,h,descend,Nat.add_sub_cancel]

theorem answer_zero (h : a.j = 0) (B : ℕ) :
    answer a B = LayerJoin.last a.table B := by
  rw [answer,h,Peel.go]
  exact Peel.view (fun ys => Peel.last a.M (Shear.order a.d a.m) ys B) (LayerJoin.rows a.table)

theorem answer_step (h : a.j = k+1) (B : ℕ) : answer a B = answer (nextSource a) B := by
  rw [answer,answer,next_level,next_rows,h,Peel.go,Nat.add_sub_cancel]
  rfl

theorem answer_length (h : a.j = 0) (B : ℕ) : (answer a B).length = LayerInit.count a B := by
  rw [answer_zero h]
  exact (congrArg List.length (LayerJoin.last_eq a.table B h)).trans (List.length_map _)

open CVP.PairStream

/-- A chronological statement indexed directly by the original online input. -/
theorem chronological (B : ℕ) (xs : List (RouteLayer.Item a.N a.n))
    (packed : rows a = xs.map RouteLayer.pack)
    (depth : ∀ x ∈ xs, x.inner.length = a.j) :
    answer a B = (outputs (RouteKey.rowRules a.M (Shear.order a.d a.m)) xs).take B := by
  rw [answer,packed]
  exact Peel.chronological _ _ _ _ _ depth

theorem ofFn_chronological (B : ℕ) (xs : Fin a.u → RouteLayer.Item a.N a.n)
    (packed : ∀ i, (a.R i,a.X i) = RouteLayer.pack (xs i))
    (depth : ∀ i, (xs i).inner.length = a.j) :
    answer a B = (outputs (RouteKey.rowRules a.M (Shear.order a.d a.m)) (List.ofFn xs)).take B := by
  apply chronological
  · rw [rows,List.map_ofFn]
    exact congrArg List.ofFn (funext packed)
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact depth i

#print axioms program
#print axioms code
#print axioms program_clean
#print axioms answer_step
#print axioms ofFn_chronological

end CVPRelease.PeelRAM
