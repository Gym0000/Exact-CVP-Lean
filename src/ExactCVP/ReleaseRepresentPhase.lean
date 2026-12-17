import ExactCVP.ReleaseRepresentMemory

/-! # Phase boundaries in one physical execution -/

namespace CVPRelease.Represent

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, run → execute
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt

variable {W : Window} {L i j a b : ℕ} {P : Prog} {s y z : CPU}
  {c d : Text} {E F : Finset ℕ} {v : Mem}

/-- A placed span together with the steps needed to concatenate prefix
certificates. The same tick count is used on both sides. -/
structure Phase (W : Window) (L : ℕ) (c : Text) (P : Prog) (s z : CPU)
    (i a : ℕ) (E : Finset ℕ) : Prop where
  trace : Edge.ExactRun W c s.mem z.mem i E
  path : DistinctRows.Placed W L c P s z i a E

theorem phase_exact (tr : Edge.ExactRun W c s.mem v i E) (hi : i ≤ a)
    (live : s.halted = false) (code : AtPC P s.pc (codeAt ctl (lowered c) s.pc))
    (limit : s.pc+(lowered c).size ≤ L) :
    ∃ z, Phase W L c P s z i a E ∧ z.mem = v := by
  obtain ⟨z, rfl, pc, running, spans⟩ := tr.steps s rfl
  have span := spans P live code L limit
  have wp := tr.writes P s rfl live code
  exact ⟨z, ⟨tr, hi, span.run, pc, running live, span, span.time,
    span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _),
    tr.frame, tr.writes, wp, wp.frame⟩, rfl⟩

theorem phase_run {post : Mem → Prop} (h : Runs W c s.mem a E post)
    (live : s.halted = false) (code : AtPC P s.pc (codeAt ctl (lowered c) s.pc))
    (limit : s.pc+(lowered c).size ≤ L) :
    ∃ z i, Phase W L c P s z i a E ∧ post z.mem := by
  obtain ⟨v, i, steps, hi, result, fr, pre⟩ := h
  obtain ⟨z, span, eq⟩ := phase_exact (s := s) (W := W) ⟨steps, fr, pre⟩ hi live code limit
  exact ⟨z, i, span, eq.symm ▸ result⟩

theorem Phase.join (h : Phase W L c P s y i a E) (g : Phase W L d P y z j b F)
    (live : s.halted = false) (code : AtPC P s.pc (codeAt ctl (lowered (.seq c d)) s.pc)) :
    Phase W L (.seq c d) P s z (i+j) (a+b) (E ∪ F) := by
  have frame := h.trace.frame.union_trans g.trace.frame
  have pre := prefixIn_seq h.trace.steps h.trace.writes g.trace.writes
  have wp := pre P s rfl live code
  have span := h.path.span.join g.path.span
  have bound := Nat.add_le_add h.path.bound g.path.bound
  have pc : z.pc = s.pc + (lowered (.seq c d)).size := by
    rw [g.path.pc, h.path.pc, Nat.add_assoc]
    rfl
  exact ⟨⟨h.trace.steps.seq g.trace.steps, frame, pre⟩, bound, span.run, pc, g.path.live,
    span, span.time, span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _),
    frame, pre, wp, wp.frame⟩

theorem Phase.next (h : Phase W L c P s y i a E)
    (code : AtPC P s.pc (codeAt ctl (lowered (.seq c d)) s.pc)) :
    AtPC P y.pc (codeAt ctl (lowered d) y.pc) := by
  rw [h.path.pc]
  exact code.second

#print axioms phase_exact
#print axioms phase_run
#print axioms Phase.join
#print axioms Phase.next

end CVPRelease.Represent
