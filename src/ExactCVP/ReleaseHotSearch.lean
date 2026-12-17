import ExactCVP.ReleaseHotBuild
import ExactCVP.ReleasePairEnd

/-! # Use the two returned tables and the original cleared score in the placed search -/
namespace CVPRelease.HotPair

open LinftySVP.Algorithm (State Memory Program)
open Spec (Basis Coeff)
open TapeRAM (Tape)
open FlagImage (Stage)
open SpineLaw (Rows)
open ActualTags (bitLift)
open HotFrames (base free leftBase Pair Output)
open CVP.Parameters (Schedule Fits)
open OrientFork (Request)
open CVPRelease.Flow (Exit)

variable {m n F G H q K : ℕ} {B : Basis m n} {t : Fin m → ℚ} {w : Tape n}
    {s z u : State} {P Z : Program} {c : Schedule} {T : ℕ → ℕ}

structure Scoring (B : Basis m n) (t : Fin m → ℚ) (F : ℕ) (v : Memory) : Prop where
  matrix : v 221 = ((v 221).toNat:ℤ)
  target : v 222 = ((v 222).toNat:ℤ)
  xHigh : 265 ≤ (v 221).toNat
  vHigh : 265 ≤ (v 222).toNat
  xEnd : (v 221).toNat + m*n ≤ F
  vEnd : (v 222).toNat + m ≤ F
  xs : Edge.TableAt v (v 221).toNat (ScoreRAM.clearedX B t)
  vs : Edge.RowAt v (v 222).toNat (ScoreRAM.clearedV B t)

theorem Scoring.keep {a b : Memory} (h : Scoring B t F a) (le : F ≤ G)
    (mx : b 221 = a 221) (vt : b 222 = a 222)
    (old : ∀ i, 265 ≤ i → i < F → b i = a i) : Scoring B t G b := by
  constructor
  · rw [mx];exact h.matrix
  · rw [vt];exact h.target
  · rw [mx];exact h.xHigh
  · rw [vt];exact h.vHigh
  · rw [mx];exact h.xEnd.trans le
  · rw [vt];exact h.vEnd.trans le
  · rw [mx]
    intro i j
    have := Edge.flat_bound i j
    have := h.xHigh
    have := h.xEnd
    exact (old _ (by omega) (by omega)).trans (h.xs i j)
  · rw [vt]
    intro i
    have := h.vHigh
    have := h.vEnd
    exact (old _ (by omega) (by omega)).trans (h.vs i)

def query (c : Schedule) (B : Basis m n) (t : Fin m → ℚ) (w : Tape n)
    (q : ℕ) (rows : Pair n) (z : State) : Request m n :=
  ⟨c,B,t,w,rows.1,rows.2,leftBase z.mem,base z.mem,q,free z.mem,
    (z.mem 221).toNat,(z.mem 222).toNat⟩

variable {rows : Pair n}

theorem enter_search (sc : Scoring B t F s.mem)
    (h : Output m F G H q (bitLift w) s.mem rows.1 rows.2 z.mem) (c : Schedule) :
    PairEnd.Entry (query c B t w q rows z) z.mem ∧ F ≤ free z.mem ∧ free z.mem ≤ H := by
  have left := h.first
  have right := h.second
  have tag := h.stock
  have low : F + 18 ≤ G := left.low.trans ((Nat.le_add_right ..).trans left.room)
  have last : G+8 ≤ free z.mem := right.le
  have lo : F ≤ free z.mem := by omega
  have high : 265 ≤ F := tag.low.trans ((Nat.le_add_right ..).trans tag.room)
  have score := sc.keep lo tag.matrix tag.target tag.prior
  refine ⟨PairEnd.from_ports tag.rows tag.cols score.matrix score.target tag.shift left.pointer
    left.count right.pointer right.count right.frontier score.xHigh score.xEnd score.vHigh score.vEnd
    tag.low (tag.room.trans lo) ?_ (left.room.trans ((Nat.le_add_right ..).trans last))
    ?_ right.room score.xs score.vs tag.data left.data right.rows right.clean,lo,?_⟩
  · change 265 ≤ leftBase z.mem; exact high.trans ((Nat.le_add_right ..).trans left.low)
  · change 265 ≤ base z.mem; exact le_trans (by omega : 265 ≤ G+8) right.low
  · exact right.bound

def searchCode (c : Schedule) (Z : Program) (pc : ℕ) :=
  lists pc ++ PairEnd.program (pc+20979) c Z

theorem search_length (c : Schedule) (Z : Program) (pc : ℕ) :
    (searchCode c Z pc).length = 28049 + 32*Z.length := by
  rw [searchCode,List.length_append,lists_length,PairEnd.length];omega

structure Result (F limit width : ℕ) (Z : Program) (s : State) (v : Coeff n) (u : State) : Prop where
  pc : u.pc = s.pc + (28049+32*Z.length)
  live : u.halted = false
  prior : TurnStack.Protected F s.mem u.mem
  low : F ≤ (u.mem 225).toNat
  high : (u.mem 225).toNat ≤ limit
  pointer : u.mem 217 = ((u.mem 217).toNat:ℤ)
  cursor : u.mem 225 = ((u.mem 225).toNat:ℤ)
  row : GroupWinner.Resident (u.mem 225).toNat width u.mem ((u.mem 217).toNat,v)
  clean : Guest.Clean (u.mem 225).toNat u.mem

theorem returned {width limit : ℕ} {v : Coeff n}
    (hd : Output m F G H q (bitLift w) s.mem rows.1 rows.2 z.mem)
    (pc : z.pc = s.pc+20979) (low : F ≤ free z.mem)
    (cap : PairEnd.limit (query c B t w q rows z) ≤ limit)
    (bits : (query c B t w q rows z).inputBits+1+2 ≤ width)
    (res : PairEnd.Return (query c B t w q rows z) Z z v u) :
    Result F limit width Z s v u := by
  refine ⟨by rw [res.pc,pc];omega,res.live,⟨res.link.trans hd.anchor,?_⟩,
    low.trans ((Nat.le_add_right ..).trans res.low),res.upper.trans cap,res.pointer,res.cursor,
    ⟨res.base,res.room,res.row,fun i => (res.fit i).trans bits⟩,res.clean⟩
  exact fun i lo lt => (res.prior i lo (lt.trans_le low)).trans (hd.stock.prior i lo lt)

#print axioms query
#print axioms searchCode
#print axioms search_length
#print axioms Scoring.keep
#print axioms enter_search
#print axioms returned
end CVPRelease.HotPair
