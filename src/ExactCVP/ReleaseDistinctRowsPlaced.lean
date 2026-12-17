import ExactCVP.ReleaseDistinctRowsBounds

/-! # Returning executions in arbitrary caller programs -/

namespace CVPRelease.DistinctRows

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, run → execute
open Edge (ExactRun)
open Split (IntTable)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt

variable {W : Window} {m v u : Mem} {n d w p k src : ℕ} {B : Bases}
variable {X : IntTable n d} {Y : IntTable n p}
variable {P : Prog} {s : CPU} {L : ℕ}

/-- A single physical execution witness with the actual tick count.
The frame holds for every reachable prefix of the caller's run. -/
structure Placed (W : Window) (L : ℕ) (t : Text) (P : Prog) (s z : CPU)
    (k cap : ℕ) (E : Finset ℕ) : Prop where
  bound : k ≤ cap
  path : execute P k s = PMF.pure z
  pc : z.pc = s.pc + (lowered t).size
  live : z.halted = false
  span : Span W L P s z k
  time : z.time ≤ s.time + W.unit L * k
  charge : z.time ≤ s.time + W.unit L * cap
  frame : SameOutside E s.mem z.mem
  prefixIn : PrefixIn t s.mem k E
  writes : WritePrefix P s k E
  prefixFrame : ∀ j ≤ k, ∀ v ∈ (execute P j s).support, SameOutside E s.mem v.mem

theorem place_run {t : Text} {E : Finset ℕ} {cap : ℕ} {post : Mem → Prop}
    (h : Runs W t s.mem cap E post) (live : s.halted = false)
    (code : AtPC P s.pc (codeAt ctl (lowered t) s.pc)) (limit : s.pc+(lowered t).size ≤ L) :
    ∃ z k, Placed W L t P s z k cap E ∧ post z.mem := by
  obtain ⟨v, k, steps, bound, result, fr, pre⟩ := h
  have path : ExactRun W t s.mem v k E := ⟨steps, fr, pre⟩
  obtain ⟨z, pc, running, both, span, cost, write, frame⟩ :=
    path.placed (post := fun u => post u ∧ SameOutside E s.mem u) ⟨result, fr⟩
      P s rfl live code L limit
  exact ⟨z, k, ⟨bound, span.run, pc, running, span, cost,
    cost.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _),
    both.2, pre, write, frame⟩, both.1⟩

/-- The destination tail is protected at every tick, even during sorting. -/
theorem distinctRows_placed (lay : Layout W B n d d) (input : Input B w X s.mem)
    (fit : Edge.FitsTable w X) (hw : width n d w ≤ W.width)
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) (limit : s.pc+248 ≤ L) :
    ∃ z k, Placed W L distinctRows P s z k (ticks n d w) (writes B n (chosen w X).length d) ∧
      z.pc = s.pc + 248 ∧ Result s.mem B w X z.mem ∧
      (∀ j ≤ k, ∀ v ∈ (execute P j s).support,
        Preserved B n d (chosen w X).length d s.mem v.mem) ∧
      k ≤ (n+1)*rate d w d ∧
      z.time ≤ s.time + W.unit L * ((n+1)*rate d w d) := by
  have len := chosen_length w X
  have h := (distinctRows_run_precise lay input fit hw).mono
    (Finset.Subset.refl _) (ticksFor_le len) (fun _ _ r => r)
  obtain ⟨z, k, path, post⟩ := place_run h live code limit
  exact ⟨z, k, path, path.pc, post, fun j hj v hv => preserved lay len (path.prefixFrame j hj v hv),
    path.bound.trans (ticks_le ..), path.charge.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (ticks_le ..)) _)⟩

/-- A separate payload table stays resident throughout the placed call. -/
theorem mappedRows_placed (lay : Layout W B n d p) (input : Input B w X s.mem)
    (fit : Edge.FitsTable w X) (hw : width n d w ≤ W.width) (pay : PayloadLayout W B src n p)
    (data : Payload src Y s.mem) (wide : Edge.FitsTable (W.env 0).width Y)
    (live : s.halted = false) (code : AtPC P s.pc (codeAt ctl (lowered mappedRows) s.pc))
    (limit : s.pc+245 ≤ L) :
    ∃ z k, Placed W L mappedRows P s z k (mappedTicks n d w p)
        (mappedWrites B n (chosen w X).length p) ∧
      z.pc = s.pc+245 ∧ MappedResult s.mem B src w X Y z.mem ∧
      (∀ j ≤ k, ∀ v ∈ (execute P j s).support,
        Preserved B n d (chosen w X).length p s.mem v.mem ∧ Edge.TableAt v.mem src Y) ∧
      k ≤ (n+1)*rate d w p := by
  have len := chosen_length w X
  have cap : selectTicks n d w + gatherTicks (chosen w X).length p ≤ mappedTicks n d w p := by
    unfold mappedTicks
    rw [gather_rate, gather_rate]
    exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) _) _
  have h := (mappedRows_run_precise lay input fit hw pay data wide).mono
    (Finset.Subset.refl _) cap (fun _ _ r => r)
  obtain ⟨z, k, path, post⟩ := place_run h live code limit
  refine ⟨z, k, path, path.pc, post, ?_, path.bound.trans (mappedTicks_le ..)⟩
  intro j hj v hv
  have saved := preserved lay len ((path.prefixFrame j hj v hv).mono mapped_sub)
  exact ⟨saved, saved.payload pay len data.table⟩

#print axioms place_run
#print axioms distinctRows_placed
#print axioms mappedRows_placed

end CVPRelease.DistinctRows
