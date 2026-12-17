import ExactCVP.ReleaseScoreFoldOrder

/-! # Placement and the branch-dependent charge -/

namespace CVPRelease.ScoreFold

open LinftySVP.Algorithm (Memory Program State bits run)
open LinftySVP.Algorithm.Structured (At fragment SameOutside testState testState_pc Op
  transfer transfer_mem transfer_pc run_transfer)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log rowView)
open ScoreRAM
open Spec (Basis Coeff)
open CVPBase.Distance (key squared denominator)

variable {m n w p q H L : ℕ} {W : Window} {s u y : Memory}
  {B : Basis m n} {t : Fin m → ℚ} {a c : Reply n} {x z : Row n}
variable {P : Program} {v b : State}

/-- The exact update counts. The comparison arms agree in length. -/
theorem update_counts (m : ℕ) (a : Reply n) (x z : Row n) :
    updateTicks m a none = 3 ∧
    updateTicks m none (some z) = scoreTicks m n + 7 ∧
    updateTicks m (some x) (some z) = scoreTicks m n + 6 := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [updateTicks, commitTicks, Nat.add_comm 1, Nat.add_assoc]

/-- On every supported prefix the fetched instruction cannot be an
indirect store, including stores that would have targeted a low cell. -/
def NoStore (P : Program) (v : State) (k : ℕ) : Prop :=
  ∀ j < k, ∀ b ∈ (run P j v).support, ∀ d x,
    Chunks.indirect b.mem P[b.pc]? ≠ some (.write d x)

theorem no_store {l : Log} (follows : Chunks.Follows P v l) (clean : stores l = []) :
    NoStore P v l.length := by
  intro j hj b hb d x eq
  have atJ := (follows j hj b hb).symm.trans eq
  have mem : (d, x) ∈ stores l :=
    List.mem_filterMap.mpr ⟨_, List.getElem_mem hj, by rw [atJ]; rfl⟩
  rw [clean] at mem
  contradiction

/-- Inherited fields include the exact PMF equation, final PC and live bit,
all prefix word and address bounds, the physical write prefix and frame,
and time bounded by tickPrice times exactly the ticks taken. -/
structure Paid (H L w m n : ℕ) (P : Program) (v b : State) (len ticks : ℕ)
    (F : Finset ℕ) (l : Log) : Prop extends Returned H L w m n P v b len ticks ticks F where
  finalFrame : SameOutside F v.mem b.mem
  length : l.length = ticks
  follows : Chunks.Follows P v l
  noStore : NoStore P v ticks

theorem pay {text : Text} {k : ℕ} {F : Finset ℕ} {l : Log} {post : Memory → Prop}
    (path : Traced (window H w m n) text v.mem y k F l) (clean : stores l = [])
    (result : post y) (live : v.halted = false)
    (code : At P v.pc (fragment ctl (lowered text) v.pc)) (limit : v.pc + (lowered text).size ≤ L) :
    ∃ b, Paid H L w m n P v b (lowered text).size k F l ∧ post b.mem := by
  obtain ⟨b, ret, frame, ends⟩ := returned_of_path
    (post := fun u => SameOutside F v.mem u ∧ post u) path.toExactRun ⟨path.frame, result⟩
    le_rfl live code limit
  have follows := path.accesses P v rfl live code
  exact ⟨b, ⟨ret, frame, path.length, follows, path.length ▸ no_store follows clean⟩, ends⟩

theorem Paid.price {len k : ℕ} {F : Finset ℕ} {l : Log} (h : Paid H L w m n P v b len k F l) :
    b.time ≤ v.time + (1 + 3*(max H L).size +
      (4*w + 2*n.size + m.size + (max H L).size + 5 + 1)^2) * k := h.time

/-- The shorter branch can be priced without knowing even the dimensions.
Its only write is to the compiler control cell. -/
theorem absent_placed (room : 256 < H) (missing : v.mem 215 = 0)
    (live : v.halted = false) (code : At P v.pc (updateProgram v.pc)) (limit : v.pc+48 ≤ L) :
    ∃ b, Paid H L 0 0 0 P v b 48 3 {ctl} [none,none,none] ∧ b.mem = v.mem.update ctl 1 ∧
      ∀ j < 3, ∀ u ∈ (run P j v).support, Chunks.indirect u.mem P[u.pc]? = none := by
  have path := absent_exact (W := window H 0 0 0) room missing
  obtain ⟨b, paid, eq⟩ := pay (post := fun s => s = v.mem.update ctl 1) path rfl rfl live code limit
  refine ⟨b, paid, eq, ?_⟩
  intro j hj u hu
  rw [paid.follows j hj u hu]
  interval_cases j <;> rfl

/-- A reusable postcondition for both the logical and placed calls. -/
structure Updated (W : Window) (p q w : ℕ) (B : Basis m n) (t : Fin m → ℚ)
    (a c : Reply n) (s y : Memory) : Prop where
  winner : Winner W w B t (advance B t a c) y
  read : readWinner n y = value (advance B t a c)
  input : Inputs W p q w B t y
  candidate : Candidate W w c y
  frame : SameOutside updateWrites s y
  unchanged : ∀ i, 258 ≤ i → y i = s i

theorem updated (h : Inputs W p q w B t s) (cand : Candidate W w c s)
    (fr : SameOutside updateWrites s y) (win : Winner W w B t (advance B t a c) y) :
    Updated W p q w B t a c s y :=
  ⟨win, win.read, h.keep (fr.mono sub_client), cand.keep fr, fr, high_frame (fr.mono sub_client)⟩

theorem update_contract (h : Inputs W p q w B t s) (old : Winner W w B t a s)
    (cand : Candidate W w c s) (wide : scoreWidth w m n + 1 ≤ (W.env 0).width) :
    Runs W updateText s (updateTicks m a c) updateWrites (Updated W p q w B t a c s) ∧
    PrefixIn updateText s (updateTicks m a c) updateWrites ∧
    Observed updateText s (updateLog p q B t a c) ∧
    stores (updateLog p q B t a c) = [] := by
  obtain ⟨_, path, win⟩ := update_exact h old cand wide
  exact ⟨path.runs (updated h cand path.frame win), path.writes, path.accesses, update_no_stores ..⟩

theorem update_placed (h : Inputs (window H w m n) p q w B t v.mem)
    (old : Winner (window H w m n) w B t a v.mem) (cand : Candidate (window H w m n) w c v.mem)
    (live : v.halted = false) (code : At P v.pc (updateProgram v.pc)) (limit : v.pc+48 ≤ L) :
    ∃ b, Paid H L w m n P v b 48 (updateTicks m a c) updateWrites (updateLog p q B t a c) ∧
      Updated (window H w m n) p q w B t a c v.mem b.mem := by
  obtain ⟨_, path, win⟩ := update_exact h old cand (window_fits ..)
  exact pay (post := Updated (window H w m n) p q w B t a c v.mem) path
    (update_no_stores ..) (updated h cand path.frame win) live code limit

/-- The chronological invariant at the register boundary is compositional
even if other caller code supplies the next optional argument. -/
theorem update_snoc {xs : List (Reply n)} (h : Inputs W p q w B t s)
    (old : Winner W w B t a s) (past : First B t xs a) (cand : Candidate W w c s)
    (wide : scoreWidth w m n + 1 ≤ (W.env 0).width) :
    Runs W updateText s (updateTicks m a c) updateWrites (fun y =>
      Updated W p q w B t a c s y ∧ First B t (xs ++ [c]) (advance B t a c) ∧
      readWinner n y = Tiny.pick B t ((replies (xs ++ [c])).filterMap id) ∧
      readWinner n y = DenseCoeff.choose B t (replies (xs ++ [c]))) := by
  obtain ⟨_, path, win⟩ := update_exact h old cand wide
  exact path.runs ⟨updated h cand path.frame win, past.snoc c, win.chronological (past.snoc c)⟩

#print axioms update_counts
#print axioms no_store
#print axioms pay
#print axioms updated
#print axioms Paid.price
#print axioms absent_placed
#print axioms update_contract
#print axioms update_placed
#print axioms update_snoc

end CVPRelease.ScoreFold
