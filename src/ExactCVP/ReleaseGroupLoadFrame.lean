import ExactCVP.ReleaseGroupLoadHigh

/-! # The precise writable regions of a visit -/

namespace CVPRelease.GroupLoad

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt FitsTable)
open Split (IntTable)
open LabelMaterial (Pairs IdsAt idTable mids deltas)
open Spec (Coeff)
open Twice (Pair Cleared keepRows selectPairs)
open TileRows (chosen)
open DualDedup (Before sliceIDs sourceWidth pipelineWindow pipelineWrites pipelineTicks finish advance)
open DedupPayload (dataWidth)

open DualDedup (touched touched_bounds le_advance)
variable {W : Window} {b : Bases} {r g m n u j k i a : ℕ} {s v z : Memory}
  {raw : List (Pair n)} {p : Pairs raw.length u} {A : IntTable u n}
  {C : Cleared m n} {h d : Coeff n} {P : Program} {t q : State}

variable {l : ℕ} {X Y : IntTable l m}

def writes (b : Bases) (r : ℕ) (X Y : IntTable l m) :=
  loadRegs ∪ pipelineWrites (b.slice r m) (b.work r m) X Y

def ticks (X Y : IntTable l m) := 15 + pipelineTicks X Y

/-- The end depends on the extracted length, independently of the two
deduplicated lengths. The first three buffers use the raw length. -/
def Bases.next (b : Bases) (r l m : ℕ) := finish (b.work r m) l m

theorem next_eq (b : Bases) (r l m : ℕ) :
    b.next r l m = b.F + 2*(r*m) + 2*r + 10*l + 2*(l*m) := by
  rw [Bases.next, Bases.work, DualDedup.finish_eq]
  omega

structure Preserved (b : Bases) (r : ℕ) (X Y : IntTable l m) (s v : Memory) : Prop where
  frame : SameOutside (writes b r X Y) s v
  caller : ∀ i, 120 ≤ i → i < 200 → v i = s i
  prior : ∀ i, 256 < i → i < b.F → v i = s i
  future : ∀ i, b.next r l m ≤ i → v i = s i
  unused : ∀ i, 256 < i → i ∉ GroupSlice.outputs (b.slice r m) l m →
    i ∉ touched (b.work r m) X → i ∉ touched (advance (b.work r m) l m) Y → v i = s i

theorem preserved (space : Space b r g m) (len : l ≤ r)
    (fr : SameOutside (writes b r X Y) s v) : Preserved b r X Y s v := by
  have := space.high
  have := Nat.mul_le_mul_right m len
  have base : b.F ≤ b.work r m := by unfold Bases.work; omega
  have first := le_advance (b.work r m) l m
  have last := le_advance (advance (b.work r m) l m) l m
  have out (i : ℕ) (e : i ∈ GroupSlice.outputs (b.slice r m) l m) :
      b.F ≤ i ∧ i < b.work r m := by
    simp only [GroupSlice.outputs, Bases.slice, Finset.mem_union, mem_rg] at e
    unfold Bases.work
    omega
  have keep (i : ℕ) (lo : 120 ≤ i) (hi : i < 200 ∨ 256 < i)
      (miss : i ∉ GroupSlice.outputs (b.slice r m) l m)
      (hx : i ∉ touched (b.work r m) X)
      (hy : i ∉ touched (advance (b.work r m) l m) Y) : v i = s i := by
    have reg : i ∉ loadRegs := fun e => by have := loadRegs_range e; omega
    apply fr
    simp only [writes, pipelineWrites, Finset.mem_union, GroupSlice.mem_writes,
      DualDedup.mem_writes, reg, miss, hx, hy, or_false, false_or]
    omega
  have before (i : ℕ) (lo : 120 ≤ i) (hi : i < 200 ∨ 256 < i) (lt : i < b.F) :
      v i = s i :=
    keep i lo hi (fun e => lt.not_ge (out i e).1)
      (fun e => lt.not_ge (base.trans (touched_bounds e).1))
      (fun e => lt.not_ge (base.trans (first.trans (touched_bounds e).1)))
  refine ⟨fr, fun i lo hi => before i lo (.inl hi) (by omega),
    fun i hi lt => before i (by omega) (.inr hi) lt, ?_,
    fun i hi => keep i (by omega) (.inr hi)⟩
  intro i hi
  unfold Bases.next finish at hi
  exact keep i (by omega) (.inr (by omega))
    (fun e => (out i e).2.not_ge (first.trans (last.trans hi)))
    (fun e => (touched_bounds e).2.not_ge (last.trans hi))
    (fun e => (touched_bounds e).2.not_ge hi)

theorem Entry.keep (e : Entry b j raw C A h p s)
    (fr : Preserved b raw.length X Y s v) : Entry b j raw C A h p v :=
  ⟨e.high.keep fr.prior, e.bank.keep fun i lo hi => fr.caller i (by omega) (by omega)⟩

#print axioms next_eq
#print axioms preserved
#print axioms Entry.keep

end CVPRelease.GroupLoad
