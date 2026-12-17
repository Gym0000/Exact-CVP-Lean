import ExactCVP.ReleaseRootReturnStage

/-!
# A single installed image with an original-rank forest in the middle

The caller supplies the usual one-tree theorem for its own kernel.
The placement of the two adapters and of the back edge is derived from
a single placement. The outgoing root reservation may start strictly
later than the descriptor's end.
-/
namespace CVPRelease.RootReturn

open LinftySVP.Algorithm (Memory Program State bits addressBits run run_add)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagImage (Local Stage)
open Spec (Basis Coeff)
open ScoreRAM (clearedX clearedV)
open CVPBase.Distance (denominator)
open ForestLoop (Batch Ready AtPC cursor)
open CVPRelease.Flow (Exit)

open ForestArgs (Args Input)
open ForestLoop (Kernel Single)
open GDD.Prob (iidList)

def returnPC (body : Kernel) (pc : ℕ) :=
  pc+46+(ForestLoop.program body (pc+46)).length

def link (body tail : Kernel) (pc : ℕ) :=
  save ++ (ForestLoop.program body (pc+46) ++ tail (returnPC body pc))

theorem link_length (body tail : Kernel) (pc : ℕ) :
    pc + (link body tail pc).length =
      returnPC body pc + (tail (returnPC body pc)).length := by
  rw [link,List.length_append,List.length_append,lengths.1,returnPC]
  omega

variable {x : Args} {m H k unit : ℕ} {P : Program} {s z : State}
    {D : Data m (Batch.fromArgs x).n} {body tail : Kernel}
    {p : PMF (List (Batch.fromArgs x).Row)}

theorem Installed.args {n : ℕ} {C : Data m n} (h : Installed C H P s z)
    (input : Input x s.mem) : Input x z.mem := by
  cases input
  constructor <;> apply Eq.trans (h.bank _ (by decide) (by decide) (by decide)) <;> assumption

theorem Installed.fresh {n : ℕ} {C : Data m n} (h : Installed C H P s z)
    (base : H+14 ≤ x.f) : Guest.Clean x.f z.mem := fun _ hi => h.clean _ (base.trans hi)

/-- Scalar input to the original (non-auxiliary) batch. The rank-sized
coefficient vectors of the batch are exactly those used in Data. -/
structure Original (x : Args) (D : Data m (Batch.fromArgs x).n) (H : ℕ) (s : State) :
    Prop where
  entry : Entry D H s
  args : Input x s.mem
  valid : x.Valid
  rank : x.l = x.n
  mode : x.aux = false
  base : H+14 ≤ x.f

theorem Original.dimension (h : Original x D H s) : (Batch.fromArgs x).n = x.n :=
  (Batch.rank x h.valid).trans h.rank

/-- The open kernel obligation is relative to the actual return from
saving. It imposes no restrictions on unrelated caller memories. -/
def Tree (x : Args) (D : Data m (Batch.fromArgs x).n) (H k unit : ℕ)
    (P : Program) (s : State) (body : Kernel) (p : PMF (List (Batch.fromArgs x).Row)) :=
  ∀ z, Installed D H P s z →
    Single P (Batch.fromArgs x) z.mem k unit (s.pc+46+87) body p

noncomputable def roots (x : Args) (p : PMF (List (Batch.fromArgs x).Row)) :=
  (iidList p x.original).map List.flatten

structure Forest (x : Args) (D : Data m (Batch.fromArgs x).n) (H k unit : ℕ)
    (P : Program) (s z : State) (body : Kernel) (p : PMF (List (Batch.fromArgs x).Row))
    (μ : PMF (Exit (List (Batch.fromArgs x).Row))) : Prop where
  saved : Installed D H P s z
  paid : Stage P z (ForestLoop.price body x k unit (s.pc+46)) (roots x p)
    (AtPC (Batch.fromArgs x) z.mem k (returnPC body s.pc) 0) μ
  law : μ.map (fun e => AppendRoots.readback (Batch.fromArgs x).n e.state.mem) = roots x p

theorem launch (h : Original x D H s) (pl : Guest.Placed P s.pc (link body tail s.pc))
    (tree : Tree x D H k unit P s body p) :
    ∃ z μ, Forest x D H k unit P s z body p μ ∧
      Guest.Placed P (returnPC body s.pc) (tail (returnPC body s.pc)) := by
  unfold link at pl
  obtain ⟨z,first⟩ := install h.entry (Compile.placed_left pl)
  have active := Compile.placed_right pl
  rw [lengths.1] at active
  have middle := Compile.placed_left active
  have visit := tree z first
  rw [← first.paid.next] at middle visit
  have high : 265 ≤ x.f := by
    have := h.entry.inputs.high
    have := h.base
    omega
  obtain ⟨μ,runForest,readback⟩ := ForestLoop.launch h.valid high (first.args h.args)
    (first.fresh h.base) first.paid.path.live middle visit
  have count : x.reps = x.original := by simp [Args.reps,h.mode]
  rw [first.paid.next,count] at runForest
  rw [count] at readback
  exact ⟨z,μ,⟨first,runForest,readback⟩,Compile.placed_right active⟩

/-- Bring the postcondition back to the original caller's memory. -/
def Framed {α : Type} (H : ℕ) (v : Memory) (post : α → State → Prop)
    (a : α) (u : State) := post a u ∧ Kept H v u.mem ∧ u.mem 257 = v 257

theorem prepend {α : Type} {n b : ℕ} {C : Data m n} {q : PMF α}
    {post : α → State → Prop} {ν : PMF (Exit α)}
    (h : Installed C H P s z) (r : Stage P z b q post ν)
    (keep : ∀ a u, post a u → Kept H z.mem u.mem) :
    ∃ ξ, Stage P s (fee H C.width+b) q (Framed H s.mem post) ξ := by
  obtain ⟨ξ,all⟩ := r.before h.paid.localRun
  refine ⟨ξ,all.segment,all.law,?_⟩
  intro y hy
  obtain ⟨res,time⟩ := all.post y hy
  have frame := h.high.seq (keep _ _ res) le_rfl
  exact ⟨⟨res,frame,frame.gap h.entry.inputs.high⟩,time⟩

#print axioms link
#print axioms launch
#print axioms prepend

end CVPRelease.RootReturn
