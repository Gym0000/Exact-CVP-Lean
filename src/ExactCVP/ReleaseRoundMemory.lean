import ExactCVP.ReleaseRoundImage

/-! # Data that must outlive an arbitrary number of complete trials -/
namespace CVPRelease.RoundImage
open LinftySVP.Algorithm (Memory State Program bits WellFormed)
open Spec (Basis Coeff)
open NextTurn (Rows Table)
open TurnTable (Request)
open RSA.RAM.Lib (WordsAt)
open TurnWinner (Data Invariant ChangeAt)
open CVP.Parameters (Schedule)
open FlagImage (Local Stage)

structure Tables where
  X : ℕ
  Y : ℕ
  xs : List Grid.Width
  ys : List Grid.Width
  N : ℕ
  labels : ℕ

structure Core (m n : ℕ) where
  B : Basis m n
  t : Fin m → ℚ
  c : Schedule
  Z : Program
  T : ℕ → ℕ
  inputLength : ℕ
  change : Tiny.Change n
  transform : ℕ
  matrix : ℕ
  target : ℕ
  refs : Tables
  source : Memory
  floor : ℕ
  top : ℕ
  width : ℕ
  growth : TrialFold.Fees

namespace Core
variable {m n : ℕ} (r : Core m n)
def script := TurnTable.requests r.refs.X r.refs.xs.length r.refs.Y r.refs.ys.length r.refs.N
def charge (rs : List Request) := (rs.map (TrialFold.fee r.growth)).sum
noncomputable def search := GridSolve.search r.B r.t r.c r.Z r.T

abbrev TableAt (v : Memory) (d : ℕ) (rs : List Request) :=
  Table v r.refs.X r.refs.xs r.refs.Y r.refs.ys r.refs.N d rs

end Core

variable {m n : ℕ}
structure Base (r : Core m n) : Prop where
  source : Data r.floor r.width r.matrix r.target r.B r.t r.source
  change : ChangeAt r.inputLength r.floor r.transform r.change r.source
  dst : 265 ≤ r.transform
  cold : 265 ≤ r.refs.X
  hot : 265 ≤ r.refs.Y
  lc : r.refs.X + 2*r.refs.xs.length ≤ r.floor
  lh : r.refs.Y + 2*r.refs.ys.length ≤ r.floor
  left : Rows r.source r.refs.X r.refs.xs
  right : Rows r.source r.refs.Y r.refs.ys
  labels : r.source 122 = (r.refs.labels:ℤ)
  level : r.refs.labels.size ≤ r.width
  scale : bits (r.source 220) ≤ r.width
  sizes : ∀ u ∈ r.refs.xs ++ r.refs.ys, u.1.size ≤ r.width ∧ u.2.size ≤ r.width
  fallback : n ≤ r.growth.fallback

/-- After the dispatch the next address and remaining count are already
installed. A call is free to use every register between entry and return. -/
structure Tail (r : Core m n) (rs : List Request) (d : ℕ) (u : Memory) : Prop where
  old : Old r.floor r.source u
  high : 265 ≤ d
  endAt : d+3*rs.length ≤ r.floor
  table : r.TableAt u d rs

structure Loop (r : Core m n) (pc : ℕ) (rs : List Request) (x : Option (Coeff n))
    (s : State) (d F : ℕ) : Prop extends Tail r rs d s.mem where
  site : s.pc = head pc
  live : s.halted = false
  well : WellFormed s
  free : s.mem 212 = (F:ℤ)
  clean : Guest.Clean F s.mem
  low : r.floor ≤ F
  room : F + r.charge rs ≤ r.top
  incumbent : Invariant F r.width r.B r.t x s.mem
  nonempty : rs = [] → x ≠ none

def Ready (r : Core m n) (pc : ℕ) : TrialFold.Ready n :=
  fun rs x s => ∃ d F, Loop r pc rs x s d F

variable {r : Core m n} {rs : List Request} {u v : Memory} {F d pc : ℕ}
    {s : State} {x : Option (Coeff n)}

theorem Base.floor (base : Base r) : 265 ≤ r.floor := base.cold.trans
  (Nat.le_of_add_right_le base.lc)

theorem Base.data (base : Base r) (old : Old r.floor r.source u) (le : r.floor ≤ F) :
    Data F r.width r.matrix r.target r.B r.t u := by
  have v := base.source
  refine ⟨v.xHigh,v.vHigh,v.xEnd.trans le,v.vEnd.trans le,?_,?_,?_,?_,?_,?_,v.hx,v.hv⟩
  · exact (old.regs 165 (by unfold fixed;decide)).trans v.rows
  · exact (old.regs 166 (by unfold fixed;decide)).trans v.cols
  · exact (old.regs 167 (by unfold fixed;decide)).trans v.matrix
  · exact (old.regs 168 (by unfold fixed;decide)).trans v.target
  · intro i j
    have := v.xHigh
    have := v.xEnd
    have := Edge.flat_bound i j
    exact (old.high _ (by omega) (by omega)).trans (v.xs i j)
  · intro i
    have := v.vHigh
    have := v.vEnd
    exact (old.high _ (by omega) (by omega)).trans (v.vs i)

theorem Base.transport (base : Base r) (old : Old r.floor r.source u) (le : r.floor ≤ F) :
    ChangeAt r.inputLength F r.transform r.change u := by
  have a := base.change
  refine ⟨a.high,a.finish.trans le,(old.regs _ (by unfold fixed;decide)).trans a.rank,
    (old.regs _ (by unfold fixed;decide)).trans a.len,
    (old.regs _ (by unfold fixed;decide)).trans a.base,?_⟩
  intro i j
  have := base.dst
  have := a.finish
  have := Edge.flat_bound i j
  exact (old.high _ (by omega) (by omega)).trans (a.table i j)

theorem rows_keep {X : ℕ} {xs : List Grid.Width}
    (data : Rows u X xs) (before : 265 ≤ X) (endAt : X+2*xs.length ≤ F)
    (old : Old F u v) : Rows v X xs := by
  intro i hi
  have h := data i hi
  exact ⟨h.high,⟨(old.high _ (by omega) (by omega)).trans h.data.1,
    (old.high _ (by omega) (by omega)).trans h.data.2⟩,h.pos⟩

theorem Tail.restore (base : Base r) (a : Tail r rs d u)
    (old : Old r.floor u v) (ptr : v 150 = u 150) (count : v 151 = u 151) :
    Tail r rs d v := by
  have all := a.old.trans old le_rfl
  have t := a.table
  have p := t.args
  refine ⟨all,a.high,a.endAt,⟨?_,rows_keep base.left base.cold base.lc all,
    rows_keep base.right base.hot base.lh all,t.high,ptr.trans t.base,count.trans t.length,
    ?_,t.valid⟩⟩
  · exact ⟨(old.regs _ (by unfold fixed;decide)).trans p.coldBase,
      (old.regs _ (by unfold fixed;decide)).trans p.cold,
      (old.regs _ (by unfold fixed;decide)).trans p.hotBase,
      (old.regs _ (by unfold fixed;decide)).trans p.hot,
      (old.regs _ (by unfold fixed;decide)).trans p.copies⟩
  · intro i
    have := a.high
    have := a.endAt
    have idx := i.isLt.trans_eq (TurnTable.encode_length rs)
    exact (old.high _ (by omega) (by omega)).trans (t.data i)

theorem Loop.ports (base : Base r) (a : Loop r pc rs x s d F) :
    NextTurn.Ports s.mem F n r.refs.labels :=
  ⟨a.free,(a.old.regs 240 (by unfold fixed;decide)).trans base.change.rank,
    (a.old.regs 122 (by unfold fixed;decide)).trans base.labels,
    (by decide : 258 ≤ 265).trans (base.floor.trans a.low),a.clean⟩

#print axioms Base.data
#print axioms Base.transport
#print axioms Tail.restore
#print axioms Loop.ports
end CVPRelease.RoundImage
