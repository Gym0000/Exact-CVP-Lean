import ExactCVP.ReleaseWindowStepSetup

/-! # Paid selection with the original budget and the original interpretation -/

namespace CVPRelease.WindowStep

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Random (bits_mul_le)
open CVPBase
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized diagonals predecessors denominator)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction Represents Arrays pivots power fourth scaled)
open ExpLoop (Exact)

variable {m n h a i H : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v : Memory}
  {C : Cache n} {W : Window}

/-- Number of discarded columns relative to the beginning of this suffix. -/
def cut {k : ℕ} (xs : Fin k → ℚ) (s : ℚ) (n : ℕ) :=
  (Pick.lowerCut xs s n (Pick.choose xs s n)).val

theorem cut_le {k : ℕ} (xs : Fin k → ℚ) (s : ℚ) (n : ℕ) : cut xs s n ≤ k :=
  Nat.le_of_lt_succ (Fin.isLt _)

/-- Even the exact number of steps of the search is invariant. -/
theorem Invariant.fuel {k : ℕ} {xs : Fin k → ℚ} {z : ℚ} (inv : Invariant xs s z n) :
    PickLoop.fuel (fun j => xs j * z) (s*z) n = PickLoop.fuel xs s n := by
  have eq (r : ℕ) : PickLoop.elapsed (fun j => xs j * z) (s*z) n r =
      PickLoop.elapsed xs s n r := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [PickLoop.elapsed, PickLoop.elapsed, ih]
      simp only [PickLoop.visitSteps, PickLoop.callSteps, PickLoop.selectSteps,
        PickLoop.bestGap, PickLoop.winner, inv.lower, inv.upper, inv.gaps]
      rfl
  rw [PickLoop.fuel, PickLoop.fuel, eq]

def search : Text := .seq setup PickLoop.text

def searchProgram (pc : ℕ) : Program := fragment ctl (lowered search) pc

theorem search_image (pc : ℕ) : searchProgram pc =
    fragment ctl (lowered setup) pc ++ PickLoop.program (pc+15) := by
  change fragment ctl (.seq (lowered setup) (lowered PickLoop.text)) pc = _
  rw [LinftySVP.Algorithm.Structured.fragment_seq]
  rfl

theorem search_size : (lowered search).size = 125 := rfl
open VarianceRAM (checked transferReg nextUses)

theorem checked_concat {b c : Program} (left : checked b = true) (right : checked c = true) :
    checked (b ++ c) = true := by
  induction b with
  | nil => exact right
  | cons op tail ih =>
    rw [checked, Bool.and_eq_true, Bool.and_eq_true] at left
    rw [List.cons_append, checked, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨left.1.1, ?_⟩, ih left.2⟩
    have use := left.1.2
    unfold nextUses at use ⊢
    cases eq : transferReg op with
    | none => rfl
    | some r =>
      rw [eq] at use
      cases tail with
      | nil => cases use
      | cons => exact use

theorem search_checked : checked (CenterRAM.image search) = true := by
  change checked (searchProgram 0) = true
  rw [search_image]
  apply checked_concat rfl
  change checked (fragment ctl (.seq (lowered PickLoop.prepare) (lowered PickLoop.candidates)) 15)
    = true
  rw [LinftySVP.Algorithm.Structured.fragment_seq]
  exact checked_concat rfl rfl

structure Chosen (a h : ℕ) (C : Cache n) (p : Fraction)
    (xs : Fin (n-h) → ℚ) (s : ℚ) (u : Memory) : Prop where
  input : Input a h C p u
  scale : u 215 = C.denominator
  num : u 216 = (positivePair p).num
  answer : PickLoop.Answer (pivots C h) (descriptor a n h) (argument p C.denominator) xs s n u

theorem search_exact (l : Room W a h (cache D X y) p H)
    (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (high : 257 ≤ a) (hh : h ≤ n)
    (hs : 0 < s) (val : (p.num : ℚ) / p.den = s) (x : Input a h (cache D X y) p u) :
    let xs := Pick.suffixData (gsLengthSq A) h
    Exact W search u (15 + PickLoop.fuel xs s n) searchWrites
      (Chosen a h (cache D X y) p xs s) := by
  intro xs
  apply (setup_exact l high hh x).seq setup_sub loop_sub
  intro v f ready
  have inv := invariant rep full hs h
  have hx := fun j => (pivot rep full h j).1
  have hp := (positivePair_spec hs val).1.scaled rep.pos
  obtain ⟨z, path, ans, fr, pre⟩ :=
    PickLoop.exact_run l.layout hn (separated high n h) hx hp ready.src
  rw [inv.fuel] at path pre
  refine ⟨z, path, ⟨x.frame high (((f.mono setup_sub).trans
    (fr.mono loop_sub)).mono search_sub), ?_, ?_, unscale inv ans⟩, fr, pre⟩
  · exact (fr _ (by simp [PickLoop.mem_writes])).trans ready.scale
  · exact (fr _ (by simp [PickLoop.mem_writes])).trans ready.num

/-- Standalone paid choice. The setup overhead is fifteen instructions,
including the indirect load of the integral scale. -/
theorem search_runs (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (high : 257 ≤ a) (hh : h ≤ n)
    (hs : 0 < s) (val : (p.num : ℚ) / p.den = s) (x : Input a h (cache D X y) p u) :
    Runs (window a h (cache D X y) p) search u (15 + PickLoop.ticks (n-h) n) searchWrites
      (Chosen a h (cache D X y) p (Pick.suffixData (gsLengthSq A) h) s) :=
  (search_exact (tight ..) rep full hn high hh hs val x).runs.mono (Finset.Subset.refl _)
    (Nat.add_le_add_left (PickLoop.fuel_le ..) 15) (fun _ _ out => out)

theorem search_placed {entry : State}
    (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (high : 257 ≤ a) (hh : h ≤ n)
    (hs : 0 < s) (val : (p.num : ℚ) / p.den = s) (x : Input a h (cache D X y) p entry.mem)
    (live : entry.halted = false) :
    let xs := Pick.suffixData (gsLengthSq A) h
    ∃ z, Chosen a h (cache D X y) p xs s z.mem ∧
      ∀ P, At P entry.pc (searchProgram entry.pc) → ∀ L, entry.pc+125 ≤ L →
      PickScan.Execution (window a h (cache D X y) p) search searchWrites P entry z
        (15 + PickLoop.fuel xs s n) (15 + PickLoop.ticks (n-h) n) L := by
  intro xs
  have top := (tight a h (cache D X y) p).layout.room
  obtain ⟨z, k, out, go⟩ := PickScan.placed search_checked
    (by rw [search_size]; exact le_trans (by decide : 125 ≤ 256) top.le)
    (fun r hr => registers r (search_sub hr)) (search_runs rep full hn high hh hs val x) live
  obtain ⟨_, path, _⟩ := search_exact (tight ..) rep full hn high hh hs val x
  refine ⟨z, out, fun P code L lim => ?_⟩
  have e := go P code L lim
  rw [Attempt.steps_unique e.path path] at e
  exact e

#print axioms searchProgram
#print axioms search_exact
#print axioms search_runs
#print axioms search_placed

end CVPRelease.WindowStep
