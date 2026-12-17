import ExactCVP.ReleaseRoundStartRate

/-! # Paid entry into the chronological round on the actual trial memory -/
namespace CVPRelease.RoundStart

open LinftySVP.Algorithm (Memory State Program run WellFormed bits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff cvpBits)
open CVP.Parameters (Schedule Cost Fits HasRate)
open Greedy (Tapes replay)

open ColdCache (Origin matrixBase targetBase finish chart)
open FlagImage (Local)
variable {m n p q f : ℕ} {B A : Basis m n} {t : Fin m → ℚ} {s a b z : State}
    {P : Program} {c : Schedule} {x : Tapes n} {us : List (Coeff n)}

/-- The old table witness is retained for clients that derive further
facts from its history. The live ports below are all indexed by the exit. -/
structure Ready (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (us : List (Coeff n)) (z : State) : Prop where
  previous : ∃ s d g, TrialTable.Ready c A t x us s ∧ Source c A t x us d g s ∧
    Origin c A t x us d g z.mem ∧
    Output (matrixBase A x d) (targetBase A x d) (s.mem 212).toNat
      (replay A x n).basis t s.mem z.mem ∧
    z.pc = s.pc+247 ∧ z.time ≤ s.time + price c s.pc n (cvpBits A t).length
  live : z.halted = false
  well : WellFormed z
  resident : Resident (replay A x n).basis c us (z.mem 131).toNat z.mem
  scorer : TurnWinner.Data (z.mem 212).toNat (scoreWidth n (cvpBits A t).length)
    (z.mem 221).toNat (z.mem 222).toNat (replay A x n).basis t z.mem
  root : z.mem 257 = 0
  clean : Guest.Clean (z.mem 212).toNat z.mem
  bound : (z.mem 212).toNat.size ≤ pointers c n (cvpBits A t).length

namespace Ready
variable (r : Ready c A t x us z)
include r

theorem cache :
    z.mem 227 = (chart (z.mem 226).toNat m n:ℤ) ∧
    z.mem 212 = (finish (z.mem 226).toNat m n:ℤ) ∧
    ColdCache.Chart (z.mem 226).toNat (replay A x n).basis t z.mem ∧
    z.mem (CacheRAM.denominator (z.mem 227).toNat n) = z.mem 220 ∧
    z.mem 220 = (Twice.inputDen (replay A x n).basis t:ℤ) := by
  obtain ⟨_,_,_,_,_,_,out,_⟩ := r.previous
  rw [out.cols,Int.toNat_natCast]
  exact ⟨out.cachePtr,out.cursor,out.toChart,out.read.2.2.1,out.resident.scale⟩

theorem observed :
    ColdCache.readCache z.mem n = LevelReuse.prepare (replay A x n).basis t ∧
    ColdCache.readBasis z.mem m n = (replay A x n).basis ∧ ColdCache.readTarget z.mem m n = t := by
  obtain ⟨_,_,_,_,_,_,out,_⟩ := r.previous
  exact out.observed

theorem addresses :
    let f := (z.mem 226).toNat
    let a := (z.mem 227).toNat
    let F := (z.mem 212).toNat
    265 ≤ f ∧ f = (z.mem 150).toNat + 3 * (z.mem 151).toNat ∧
    f + 2 * (m*n+m) = a ∧ a + CacheRAM.cells n = F ∧
    TurnStack.Entry F z.mem := by
  intro f a F
  have free : a + CacheRAM.cells n = F := by
    unfold a F
    rw [r.cache.1,r.cache.2.1,Int.toNat_natCast,Int.toNat_natCast]
    rfl
  have old : f = (z.mem 150).toNat + 3 * (z.mem 151).toNat := by
    unfold f
    rw [r.resident.endAt,r.resident.table.base,r.resident.length]
    simp only [Int.toNat_natCast]
  obtain ⟨_,_,_,_,_,_,out,_⟩ := r.previous
  refine ⟨by unfold f; rw [out.cols,Int.toNat_natCast]; exact out.startHigh,old,?_,free,?_⟩
  · unfold f a
    rw [out.cols,out.cachePtr,Int.toNat_natCast,Int.toNat_natCast,chart,ColdCache.residual,
      RawCache.base,RawCache.base]
    ring
  · unfold F
    rw [out.cursor,Int.toNat_natCast]
    exact ⟨out.resident.high,out.cursor,out.resident.clean⟩

theorem fresh_sizes :
    let W := pointers c n (cvpBits A t).length
    (z.mem 226).toNat.size ≤ W ∧ (z.mem 227).toNat.size ≤ W ∧
    (z.mem 212).toNat.size ≤ W ∧
    ∀ i ≤ (z.mem 212).toNat, i.size ≤ W := by
  have all (i : ℕ) (hi : i ≤ (z.mem 212).toNat) := (Nat.size_le_size hi).trans r.bound
  obtain ⟨_,_,col,top,_⟩ := r.addresses
  exact ⟨all _ (by omega),all _ (by omega),r.bound,all⟩

theorem actions (prev : TrialTable.Ready c A t x us s) (search : Warm.Search n PMF) :
    TrialTable.actions (replay A x n).basis t z.mem search =
      TrialTable.actions (replay A x n).basis t s.mem search :=
  (r.resident.turns t search).trans (prev.image.turns prev.rows t search).symm

theorem law (prev : TrialTable.Ready c A t x us s) (Z : Program) (T : ℕ → ℕ) :
    TrialTable.walk (replay A x n).basis t z.mem c Z T =
      TrialTable.walk (replay A x n).basis t s.mem c Z T := by
  rw [TrialTable.walk,r.actions prev]
  rfl

theorem observed_law (prev : TrialTable.Ready c A t x us s) (Z : Program) (T : ℕ → ℕ) :
    TrialTable.walk (ColdCache.readBasis z.mem m n) (ColdCache.readTarget z.mem m n) z.mem c Z T =
      TrialTable.walk (replay A x n).basis t s.mem c Z T := by
  rw [r.observed.2.1,r.observed.2.2]
  exact r.law prev Z T

end Ready

structure Transition (P : Program) (c : Schedule) (A : Basis m n) (t : Fin m → ℚ)
    (x : Tapes n) (us : List (Coeff n)) (s z : State) : Prop where
  input : TrialTable.Ready c A t x us s
  physical : ∃ a b, Stages P s a b z (s.mem 221).toNat (s.mem 222).toNat
    (s.mem 212).toNat (replay A x n).basis t
  path : Local P s z (price c s.pc n (cvpBits A t).length)
  pc : z.pc = s.pc + 247
  post : Ready c A t x us z

/-- Arbitrary placement. The proof uses no support, main-regime or
extra width assumption on this physical input. -/
theorem execute (full : LinearIndependent ℚ A.col) (r : TrialTable.Ready c A t x us s)
    (here : At P s.pc (program s.pc)) : ∃ z, Transition P c A t x us s z := by
  obtain ⟨d,g,src⟩ := entry full r
  have ind := (Greedy.replay_represents A x full n).independent
  obtain ⟨a,b,z,e⟩ := stages src.input ind r.live here
  have out := e.output
  have hm := (InputBounds.input full t).rows
  have paid := e.paid hm src.width r.bound
  have saved := src.keep r out.toFrame
  have site := e.charged.next
  refine ⟨z,r,⟨a,b,?_⟩,paid,site,⟨s,d,g,r,src,saved,out,site,paid.time⟩,
    paid.live,paid.well r.well,?_,?_,out.root,out.read.2.2.2,?_⟩
  · rw [src.input.matrixPtr,src.input.targetPtr,Int.toNat_natCast,Int.toNat_natCast]
    exact e
  · rw [out.low 131 (by unfold ColdCache.held; decide) (by decide)]
    exact out.retained r.image r.rows
  · rw [out.cursor,out.resident.matrixPtr,out.resident.targetPtr,Int.toNat_natCast,
      Int.toNat_natCast,Int.toNat_natCast]
    exact out.score (ColdCache.wire full t x)
  · rw [out.cursor,Int.toNat_natCast]
    exact pointer_le hm r.bound

namespace Transition
variable (e : Transition P c A t x us s z)
include e

theorem output : Output (s.mem 221).toNat (s.mem 222).toNat (s.mem 212).toNat
    (replay A x n).basis t s.mem z.mem := by
  obtain ⟨_,_,h⟩ := e.physical
  exact h.output

theorem prefix_at {j : ℕ} {y : State} (hj : j ≤ ticks m n) (hy : y ∈ (run P j s).support) :
    let L := (cvpBits A t).length
    y.halted = false ∧ SameOutside (writes (s.mem 212).toNat m n) s.mem y.mem ∧
    y.time ≤ s.time + price c s.pc n L ∧
    y.peak ≤ s.peak + spacePrice c s.pc n L ∧
    LinftySVP.Algorithm.space y.mem ≤ s.peak + spacePrice c s.pc n L := by
  obtain ⟨_,_,h⟩ := e.physical
  have safe := h.safe e.path.time j hj y hy
  rw [TapeRAM.baseline_eq e.input.well] at safe
  exact safe

theorem law (Z : Program) (T : ℕ → ℕ) :
    TrialTable.walk (replay A x n).basis t z.mem c Z T =
      TrialTable.walk (replay A x n).basis t s.mem c Z T := e.post.law e.input Z T

end Transition

#print axioms Ready.addresses
#print axioms Ready.fresh_sizes
#print axioms Ready.observed_law
#print axioms execute
#print axioms Transition.prefix_at
#print axioms Transition.law
end CVPRelease.RoundStart
