import ExactCVP.ReleaseRoundStartMemory

/-! # Recovering the canonical input after the table allocation -/
namespace CVPRelease.RoundStart

open LinftySVP.Algorithm (Memory State Program run WellFormed bits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff cvpBits)
open CVP.Parameters (Schedule Cost Fits HasRate)
open Greedy (Tapes replay)

open ColdCache (Origin frontier matrixBase targetBase tracked)
open TrialTable (Arrays Rows total)
open FlagLayout (Bases)
variable {m n p q f : ℕ} {B A : Basis m n} {t : Fin m → ℚ} {s a b z : State}
    {P : Program} {c : Schedule} {x : Tapes n} {us : List (Coeff n)}
variable {d : Bases} {g X : ℕ} {u v : Memory}

/-- Transport the original grid, the older cache and all movement data
past writes that may change the descriptor ports or the scorer. -/
theorem carry (h : Origin c A t x us d g u) (keep : ∀ j, tracked j → v j = u j)
    (fr : FlagBank.Before (frontier c A x g) u v)
    (arrays : Arrays (replay A x n).basis c (RawCache.dest g m n) v)
    (rows : Rows (replay A x n).basis c us (RawCache.dest g m n) v) :
    Origin c A t x us d g v := by
  obtain ⟨r,input,older,regs⟩ := h.previous
  obtain ⟨lo,mid,hi⟩ := ColdCache.order c A x g
  have high := h.high
  have args := arrays.args
  refine ⟨⟨r,input,older.seq fr (by omega),fun i hi => (keep _ hi).trans (regs i hi)⟩,
    WarmClear.Caches.keep_cache h.raw ?_,
    ⟨rows.registers.1.counters,args.coldBase,args.cold,arrays.coldWords,args.hotBase,
      args.hot,arrays.hotWords⟩,h.total⟩
  intro i low lt
  change i < RawCache.dest g m n at lt
  exact fr _ (by omega) (by omega)

/-- The table starts at the old filter frontier. The current cursor is
already past all descriptor triples, including the fallback. -/
structure Source (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (us : List (Coeff n)) (d : Bases) (g : ℕ) (s : State) : Prop where
  old : Origin c A t x us d g s.mem
  first : (s.mem 131).toNat = RawCache.dest g m n
  table : s.mem 150 = (frontier c A x g:ℤ)
  free : (s.mem 212).toNat = frontier c A x g + 3*total (replay A x n).basis c
  input : ColdCache.Input (matrixBase A x d) (targetBase A x d) (s.mem 212).toNat
    (replay A x n).basis t s.mem
  width : ColdCache.width (replay A x n).basis t s.mem ≤
    ColdCache.dataBound c n (cvpBits A t).length

theorem entry (full : LinearIndependent ℚ A.col) (r : TrialTable.Ready c A t x us s) :
    ∃ d g, Source c A t x us d g s := by
  obtain ⟨y,prev,_,base,fr,_⟩ := r.previous
  obtain ⟨d,g,orig,ptr⟩ := ColdCache.origin prev
  have small := prev.bound
  rw [ptr,Int.toNat_natCast] at small fr
  obtain ⟨lo,mid,hi⟩ := ColdCache.order c A x g
  have high := orig.high
  have keep := TurnTable.preserved (by omega : 258 ≤ frontier c A x g) fr
  have first : (s.mem 131).toNat = RawCache.dest g m n := by
    rw [keep.saved 131 (by decide),orig.lists.coldBase,Int.toNat_natCast]
  have image := r.image
  have rows := r.rows
  rw [first] at image rows
  have saved := carry orig (v := s.mem)
    (fun j hj => keep.saved j (by unfold tracked at hj; omega))
    (fun i hl lt => keep.earlier i (by omega) lt) image.arrays rows
  have free : (s.mem 212).toNat = frontier c A x g + 3*total (replay A x n).basis c := by
    rw [image.out.next,Int.toNat_natCast]
    rfl
  have curr : s.mem 212 = ((s.mem 212).toNat:ℤ) := by
    rw [image.out.next,Int.toNat_natCast]
  exact ⟨d,g,saved,first,base.trans ptr,free,
    saved.header.input (by omega) curr r.clean,saved.width_le full small⟩

theorem Frame.rows (fr : Frame f u v) (src : Rows B c us X u) (le : X ≤ f) :
    Rows B c us X v := by
  obtain ⟨o,lo,hi,len,args,data⟩ := src
  have r := args.input
  have q := args.counters
  refine ⟨o,lo,hi,len,⟨?_,?_⟩,FlagBank.table data lo (hi.trans le) fr.high⟩
  · cases r
    constructor <;> apply Eq.trans (fr.low _ (by unfold ColdCache.held; decide) (by decide)) <;>
      assumption
  · cases q
    constructor <;> apply Eq.trans (fr.low _ (by unfold ColdCache.held; decide) (by decide)) <;>
      assumption

theorem Frame.arrays (fr : Frame f u v) (src : Arrays B c X u) (le : GridSwitch.next B c X ≤ f) :
    Arrays B c X v := by
  obtain ⟨cold,hot⟩ := TrialTable.layout B c X
  have high := src.high
  have reg := src.args
  refine ⟨high,?_,?_,?_⟩
  · cases reg
    constructor <;> apply Eq.trans (fr.low _ (by unfold ColdCache.held; decide) (by decide)) <;>
      assumption
  · intro i
    have := i.isLt.trans_eq (GridRAM.pack_length _)
    exact (fr.high _ (by omega) (by omega)).trans (src.coldWords i)
  · intro i
    have := i.isLt.trans_eq (GridRAM.pack_length _)
    exact (fr.high _ (by omega) (by omega)).trans (src.hotWords i)

theorem Source.keep (h : Source c A t x us d g s) (r : TrialTable.Ready c A t x us s)
    (fr : Frame (s.mem 212).toNat s.mem v) : Origin c A t x us d g v := by
  have image := r.image
  have rows := r.rows
  rw [h.first] at image rows
  have le : frontier c A x g ≤ (s.mem 212).toNat := by rw [h.free]; exact Nat.le_add_right ..
  exact carry h.old
    (fun j hj => fr.low j (by unfold tracked at hj; unfold ColdCache.held; omega)
      (by unfold tracked at hj; omega))
    (fun i hl lt => fr.high i hl (lt.trans_le le))
    (fr.arrays image.arrays le) (fr.rows rows ((GridSwitch.nextBound ..).1.trans le))

#print axioms carry
#print axioms entry
#print axioms Frame.rows
#print axioms Frame.arrays
#print axioms Source.keep
end CVPRelease.RoundStart
