import ExactCVP.ReleaseTurnStackNested

/-! # Instantiation at the physical orientation fork -/

namespace CVPRelease.TurnStack

open LinftySVP.Algorithm (Program State Memory run run_add bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg Checked)

open CVPRelease.Flow (Exit Segment)
open FlagImage (Stage)
open Spec (Coeff)
open OrientFork (Resident)

open OrientFork (Request Raw Caps Supplies)

/-- All original arguments keep their addresses. Only the free boundary is advanced. -/
def lifted {m n : ℕ} (r : Request m n) (rs : List Reg) : Request m n :=
  { r with F := top r.F rs + 1 }

def forkPC (rs : List Reg) (pc : ℕ) := pc + ticks rs + 2 + 5

def fork (rs : List Reg) (dense : Text) : Text := switchCall rs (OrientFork.program dense)

theorem fork_size (rs : List Reg) (dense : Text) :
    (lowered (fork rs dense)).size = 2*ticks rs + 315 + (lowered dense).size := by
  rw [fork, switchCall, call_size, adapt_size, OrientFork.size]
  omega

variable {m n F H B : ℕ} {r : Request m n} {rs : List Reg} {dense body : Text}
    {P Z : Program} {s z y : State} {cap : Caps} {T : ℕ → ℕ}
    {p : PMF (Coeff n)} {μ : PMF (Exit (Coeff n))}

theorem Handoff.raw (h : Handoff P r.F rs s z) (raw : Raw r s.mem) :
    Raw (lifted r rs) z.mem := by
  obtain ⟨_, _, free, _, _, low, high⟩ := h.layout
  have far : r.F ≤ (lifted r rs).F := by simp only [lifted, top]; omega
  have grow {a d} (l : OrientFork.Below r.F a d) : OrientFork.Below (lifted r rs).F a d :=
    ⟨l.high, l.last.trans far⟩
  have row {a d} {x : Coeff d} (l : OrientFork.Below r.F a d) (old : Edge.RowAt s.mem a x) :
      Edge.RowAt z.mem a x := by
    have := l.high
    have := l.last
    exact fun i => (high _ (by omega) (by omega)).trans (old i)
  have table {a d} {X : Split.IntTable d n} (l : OrientFork.Below r.F a (d*n))
      (old : Edge.TableAt s.mem a X) : Edge.TableAt z.mem a X :=
    Edge.tableAt_iff_flat.mpr (row l (Edge.tableAt_iff_flat.mp old))
  have g := raw.regs
  have l := raw.layout
  exact ⟨raw.pos, ⟨grow l.left, grow l.right, grow l.shift, grow l.matrix, grow l.target⟩,
    ⟨(low 120 (by decide) (by decide) (by decide)).trans g.rows,
     (low 121 (by decide) (by decide) (by decide)).trans g.cols,
     (low 122 (by decide) (by decide) (by decide)).trans g.q,
     (low 123 (by decide) (by decide) (by decide)).trans g.h,
     (low 124 (by decide) (by decide) (by decide)).trans g.u,
     (low 125 (by decide) (by decide) (by decide)).trans g.v,
     (low 126 (by decide) (by decide) (by decide)).trans g.x,
     (low 127 (by decide) (by decide) (by decide)).trans g.y,
     (low 128 (by decide) (by decide) (by decide)).trans g.shift,
     free,
     (low 130 (by decide) (by decide) (by decide)).trans g.matrix,
     (low 131 (by decide) (by decide) (by decide)).trans g.target⟩,
    table l.left raw.left, table l.right raw.right, row l.shift raw.shift,
    table l.matrix raw.matrix, row l.target raw.target⟩

/-- The wrapper consumes just the two needed endpoint projections of the fork's frame. -/
theorem fork_exit {x : Coeff n}
    (h : OrientFork.Output (lifted r rs) dense z x y) :
    SwitchEnds (OrientFork.program dense) z (top r.F rs) x y := by
  refine ⟨h.live, h.pc.trans (OrientFork.exit_eq ..), ⟨h.kept.bank _ (by decide) (by decide),
    fun i lo lt => h.kept.high i (by omega) lt⟩, h.resident⟩

noncomputable def forkCost (r : Request m n) (rs : List Reg) (dense : Text) (pc : ℕ) (cap : Caps) :=
  let q := lifted r rs
  adaptCost (top r.F rs) (addressBits r.F)
    (q.cost q.inputBits (OrientFork.exitPC dense (forkPC rs pc)) cap)

/-- On sparse inputs the dense slot is never required. On dense inputs its
placement is computed from the actual stack, transfer and backup lengths. -/
theorem fork_stage (ok : Valid rs) (entry : Entry r.F s.mem) (raw : Raw r s.mem)
    (live : s.halted = false) (here : At P s.pc (code (fork rs dense) s.pc))
    (slot : r.cutoff < r.count → Supplies (lifted r rs) dense cap Z T P (forkPC rs s.pc)) :
    ∃ a μ ν, CallRun P rs (adapt (OrientFork.program dense)) s r.F (r.law Z T) a
      (forkCost r rs dense s.pc cap) μ ν := by
  apply switch_stage ok entry live here
  intro z hand site
  have pc : z.pc = forkPC rs s.pc := hand.layout.2.1
  obtain ⟨μ, call, _⟩ := OrientFork.caller (hand.raw raw) hand.clean hand.layout.1 site
    (by rw [pc]; exact slot : (lifted r rs).cutoff < (lifted r rs).count →
      Supplies (lifted r rs) dense cap Z T P z.pc)
  have stage := call.stage
  rw [pc] at stage
  exact ⟨μ, post_of_stage stage (fun _ _ g => fork_exit g)⟩

/-- The law of the words actually selected by 217 in the final RAM. -/
theorem read_law (h : Stage P s B p (Done rs body s F) μ) :
    μ.map (fun e => OrientFork.read n e.state.mem) = p := by
  rw [← h.law]
  exact Flow.bind_on fun e he => congrArg PMF.pure (h.post e he).1.result.row.read_eq

#print axioms fork
#print axioms fork_size
#print axioms Handoff.raw
#print axioms fork_stage
#print axioms read_law

end CVPRelease.TurnStack
