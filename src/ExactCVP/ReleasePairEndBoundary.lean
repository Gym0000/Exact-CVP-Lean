import ExactCVP.ReleasePairEndChoice

/-! # Placed boundary executions in a host with a prefix and continuation -/
namespace CVPRelease.PairEnd.Boundary

open LinftySVP.Algorithm (Memory State Program run run_add)
open LinftySVP.Algorithm.Structured (At)
open CVP.Parameters (Schedule paper paper_fits)
open OrientFork (Request)
open Spec (Coeff)

variable {m n : ℕ}

def host (c : Schedule) (Z : Program) : Program :=
  [.halt] ++ program 1 c Z ++ [.halt]

theorem here (c : Schedule) (Z : Program) :
    Guest.Placed (host c Z) 1 (program 1 c Z) := by
  have h : At (host c Z) 0 (([.halt] : Program) ++ program 1 c Z) := (At.self _).left
  exact h.right

/-- Adversarial contents of the transfer destinations, link and result
registers. Only the ten ports and the high payload are initialized as inputs. -/
noncomputable def load (r : Request m n) (u : Memory) : Memory :=
  let v := (((u.update 20 (-7)).update 122 (-3)).update 123 (2^250)).update 129 (-13)
  let a := ((v.update 217 (-19)).update 225 (-8)).update 257 (-(2^251))
  let b := (((a.update 241 m).update 240 n).update 221 r.matrix).update 222 r.target
  let d := (((b.update 158 r.shift).update 159 r.x).update 157 r.u).update 218 r.y
  (d.update 41 r.v).update 248 r.F

noncomputable def initial (r : Request m n) (u : Memory) : State :=
  ⟨1,load r u,false,71,0⟩

theorem ports (r : Request m n) (u : Memory) : Ports r (load r u) := by
  constructor <;> simp [load,Finsupp.update_apply]

theorem above (r : Request m n) (u : Memory) (i : ℕ) (hi : 265 ≤ i) :
    load r u i = u i := by
  simp (disch := omega) only [load,Finsupp.update_apply,ite_eq_right]

theorem dirty (r : Request m n) (u : Memory) :
    load r u 20 = -7 ∧ load r u 122 = -3 ∧ load r u 123 = 2^250 ∧
    load r u 129 = -13 ∧ load r u 217 = -19 ∧ load r u 225 = -8 ∧
    load r u 257 = -(2^251) := by
  simp [load,Finsupp.update_apply]

theorem prepare {r : Request m n} {u : Memory}
    (l : DenseFeed.Layout (OrientLink.data r)) (a : DenseFeed.Arrays (OrientLink.data r) u)
    (clean : Guest.Clean r.F u) : Entry r (initial r u).mem :=
  ⟨ports ..,l,a.keep l (fun i hi _ => above r u i hi),
    fun i hi => (above r u i (l.high.trans hi)).trans (clean i hi)⟩

/-- The five bases coincide at the smallest possible frontier. -/
noncomputable def zero (c : Schedule) (xs ys : List (Coeff 0)) : Request 0 0 :=
  ⟨c,0,0,fun _ => false,xs,ys,265,265,265,265,265,265⟩

theorem zero_entry (c : Schedule) (xs ys : List (Coeff 0)) :
    Entry (zero c xs ys) (initial (zero c xs ys) 0).mem := by
  apply prepare
  · constructor <;> constructor <;> simp [OrientLink.data,zero]
  · exact ⟨fun _ j => Fin.elim0 j, fun _ j => Fin.elim0 j, fun j => Fin.elim0 j,
      fun i => Fin.elim0 i, fun j => Fin.elim0 j⟩
  · exact fun _ _ => rfl

def wide : Schedule := ⟨2^135+7,2^240+3⟩

/-- A nonempty list of empty rows occupies no words. The other list is
empty. The guest is skipped, including its halt instruction. -/
theorem oversized :
    let r := zero wide [] [0,0]
    let s := initial r 0
    ∃ z, run (host wide [.halt]) 86 s = PMF.pure z ∧ z.pc = 7103 ∧
      z.halted = false ∧ z.mem 122 = ((2^240+3 : ℕ) : ℤ) ∧
      z.mem 123 = ((2^135+7 : ℕ) : ℤ) ∧ z.mem 124 = 0 ∧ z.mem 125 = 2 ∧
      z.mem 257 = -(2^251) ∧ z.mem 217 = 266 ∧ z.mem 225 = 266 ∧
      z.mem 33 = 0 ∧ z.mem 220 = 0 ∧ Guest.Clean 266 z.mem := by
  intro r s
  have e : Entry r s.mem := zero_entry ..
  obtain ⟨z,path,_,post,ptr,top,_,fresh,idx,key⟩ :=
    PairEnd.empty (r := r) (s := s) (Nat.succ_pos _) (.inl rfl) e rfl (here wide [.halt])
  rw [show 5*(0 - CVP.Parameters.hot r.c 0)+8*0+86 = 86 by simp] at path
  have b := post.raw.regs
  exact ⟨z,path,post.pc,post.live,b.q,b.h,b.u,b.v,post.link.trans (dirty r 0).2.2.2.2.2.2,
    ptr,top,idx,key,fresh⟩

/-- Nonzero counts with zero stride really reach the dense body. This
dispatch test needs no assumption on Z and makes no execution claim past it. -/
theorem dense_entry (Z : Program) :
    let r := zero paper [0,0] [0]
    let s := initial r 0
    ∃ d, run (host paper Z) (18+(r.frontTicks+1)) s = PMF.pure d ∧
      d.pc = 48 ∧ d.mem 129 = 266 ∧ d.mem 265 = -(2^251) ∧
      d.mem 124 = 2 ∧ d.mem 125 = 1 ∧ d.mem 210 = 0 ∧ d.halted = false ∧
      Guest.Placed (host paper Z) d.pc (OrderPair.program d.pc Z) := by
  intro r s
  have e : Entry r s.mem := zero_entry ..
  obtain ⟨a,b,pre⟩ := start (s := s) e (by decide) rfl (here paper Z)
  obtain ⟨d,route⟩ := OrientSwitch.route (body := OrientLink.slot Z) pre.raw r.inputBits
    pre.save.path.live pre.here le_rfl
  have entry := route.entry pre.high pre.clean (by decide)
  have link := (route.paid.frame 265 (by rw [OrientFork.mem_low]; decide)).trans
    (pre.saved.trans (dirty r 0).2.2.2.2.2.2)
  refine ⟨d,?_,?_,entry.raw.regs.free,link,entry.raw.regs.u,entry.raw.regs.v,entry.flag,
    entry.live,entry.placed⟩
  · rw [run_add,pre.run_eq,PMF.pure_bind]
    exact route.paid.span.run
  · rw [entry.site,pre.next]; rfl

/-- The complete zero-stride dense call uses the actual triangle
hypothesis. There is no geometric or list-size hypothesis. -/
theorem dense_zero {Z : Program} (tri : Spec.Triangle Z (1/648)) :
    let r := zero paper [0,0] [0]
    let s := initial r 0
    ∃ T K μ, Detailed (host paper Z) Z T K r s μ ∧
      ∀ e ∈ μ.support, e.value = 0 ∧ e.state.mem 257 = -(2^251) ∧
        265 ≤ e.state.mem 217 ∧ e.state.mem 217 ≤ e.state.mem 225 ∧
        266 ≤ e.state.mem 225 ∧ Guest.Clean (e.state.mem 225).toNat e.state.mem := by
  intro r s
  have e : Entry r s.mem := zero_entry ..
  obtain ⟨T,K,_,rate,calls⟩ := Signed.calls_of_triangle Z tri
  obtain ⟨μ,h⟩ := detailed (s := s) (r := r) paper_fits calls rate e rfl (here paper Z)
  refine ⟨T,K,μ,h,?_⟩
  intro y hy
  have post := (h.stage.post y hy).1
  obtain ⟨lo,ge,room,_⟩ := post.signed
  change (265 : ℤ) < y.state.mem 225 at ge
  exact ⟨funext (fun i => Fin.elim0 i),post.link.trans (dirty r 0).2.2.2.2.2.2,
    lo,by omega,by omega,post.clean⟩

#print axioms host
#print axioms zero_entry
#print axioms oversized
#print axioms dense_entry
#print axioms dense_zero
end CVPRelease.PairEnd.Boundary
