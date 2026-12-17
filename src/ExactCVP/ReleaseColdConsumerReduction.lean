import ExactCVP.ReleaseColdConsumerData

/-! # Transport a numerical bill from the literal input to the placed direct call -/
namespace CVPRelease.ColdConsumer

open LinftySVP.Algorithm (State Program Memory)
open CVP.Parameters (Schedule Cost Fits cold)
open ReleaseImage (Plan Source actual current coldArgs coldView Cold)
open Greedy (Tapes replay)
open TrialStock (atReg)
open Spec (Basis Coeff cvpBits)

variable {m n F pc : ℕ} {p : Plan} {c : Schedule} {grant time U : Cost}
    {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n} {us : List (Coeff n)}
    {z s : State} {P S Z : Program} {T : ℕ → ℕ} {q : Grid.Width}

/-- The movement sample is mathematical input. Its address and the two
score addresses are read from the original round, before the push. -/
def atSource (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (us : List (Coeff n)) (q : Grid.Width) (v : Memory) :=
  request c A t x us q (atReg v 239) (atReg v 221) (atReg v 222) (atReg v 224)

/-- The descriptor agrees as data, even at repeated widths and for
non-reduced fractions. Only the occupied high interval is read here. -/
theorem request_eq {r : RoundImage.Core m n} {inc : ℕ}
    (h : Source c A t x us z)
    (e : RoundStack.Start P r ListInvoke.direct pc F inc s)
    (source : r.source = z.mem) (floor : r.floor = atReg z.mem 212) (q : Grid.Width) :
    ListInvoke.request (coldArgs c n F z.mem q) (coldView (current A x) t z.mem)
      (current A x) t s.mem = atSource c A t x us q z.mem := by
  have high := h.stock.moves.high
  have room := h.tower.2.2.2.2.2.1
  rw [← floor] at room
  have rows := e.moves high room
  rw [source] at rows
  have eq := rows.trans h.stock.moves.both.2.1
  simp only [ListInvoke.request,coldArgs,coldView,atSource,request,eq]

/-- The incoming pointers are all below the unpushed cursor already.
The caller only has to bound the new cursor in bits. -/
theorem incoming (h : Source c A t x us z) (space : p.coldCells = directCells grant)
    (e : RoundStack.Start P (actual p c A t x z Z T) ListInvoke.direct pc F
      (actual p c A t x z Z T).growth.direct s) (q : Grid.Width) :
    Incoming (atSource c A t x us q z.mem) (F+38) (atReg z.mem 226) (atReg z.mem 227)
      (s.pc+19) P (p.cap c n (cvpBits A t).length) := by
  obtain ⟨_,wire,matrix,target,_,moves,_,columns,_,cache⟩ := h.tower
  have old : atReg z.mem 212 ≤ F := e.floor
  have before {i k : ℕ} (le : i+k ≤ atReg z.mem 212) : i ≤ F+38 :=
    (Nat.le_add_right ..).trans (le.trans (old.trans (Nat.le_add_right ..)))
  exact ⟨before wire,before matrix,before target,before moves,before columns,before cache,
    (reservation h space e).2.2.1,(Nat.le_add_right ..).trans (placed_end e.site)⟩

/-- Specialize once at the body PC. The amount of memory passed to
`ColdFee` is precisely the caller's allowance including its own frame. -/
theorem body_invoice (space : p.coldCells = directCells grant)
    (pay : PerList p c P grant time) (h : Source c A t x us z)
    (hx : x ∈ (Greedy.history A (Driver.rounds n) S U n).support)
    (hu : TrialStock.Sampled (replay A x n).basis c S U us)
    (mem : q ∈ TrialTable.coldPairs (current A x) c)
    (e : RoundStack.Start P (actual p c A t x z Z T) ListInvoke.direct pc F
      (actual p c A t x z Z T).growth.direct s) :
    let L := (cvpBits A t).length
    let r := actual p c A t x z Z T
    let args := coldArgs c n F z.mem q
    let view := coldView (current A x) t z.mem
    let D := ListInvoke.request args view (current A x) t s.mem
    Invoice D args.F view.columns args.cache (s.pc+19) P
      (F+r.growth.direct) r.width (time n L) := by
  intro L r args view D
  have live := live_of_source h hx hu mem e.base
  have inputs := incoming h space e q
  have bill := pay A t x us q live (F+38) (atReg z.mem 239) (atReg z.mem 221)
    (atReg z.mem 222) (atReg z.mem 224) (atReg z.mem 226) (atReg z.mem 227) (s.pc+19) inputs
  have eq : D = atSource c A t x us q z.mem := request_eq h e rfl rfl q
  have endAt : F+r.growth.direct = F+38+grant n L := (reservation h space e).1
  rw [eq,endAt]
  exact bill

/-- Direct reduction of the numerical branch at any worker location.
The two dispatch pairs in `Cold` are needed for execution. The price
itself only uses membership of the raw grid pair and the actual entry. -/
theorem cold_of_perList (space : p.coldCells = directCells grant)
    (pay : PerList p c P grant time) (h : Source c A t x us z)
    (hx : x ∈ (Greedy.history A (Driver.rounds n) S U n).support)
    (hu : TrialStock.Sampled (replay A x n).basis c S U us)
    (Z : Program) (T : ℕ → ℕ) (pc : ℕ) :
    let L := (cvpBits A t).length
    let r := actual p c A t x z Z T
    Cold P Z T c A t x z r.width r.top r.growth pc (price p c P time n L) := by
  intro L r
  unfold Cold
  intro B F s q mem e _ _ args view D
  have entry : RoundStack.Start P (actual p c A t x z Z T) ListInvoke.direct pc F
      (actual p c A t x z Z T).growth.direct s := e
  have paid := body_invoice space pay h hx hu mem entry
  obtain ⟨b,rated,tail,total⟩ := (invoice_iff args view B t s).mp paid
  exact ⟨b,rated,tail,total.trans (Nat.add_le_add_right (header_le h space mem entry) _)⟩

/-- Execution with the actual cold law and the caller's scoring width. -/
theorem direct {ρ δ : ℝ} (fit : Fits c ρ δ) (space : p.coldCells = directCells grant)
    (pay : PerList p c P grant time) (h : Source c A t x us z)
    (hx : x ∈ (Greedy.history A (Driver.rounds n) S U n).support)
    (hu : TrialStock.Sampled (replay A x n).basis c S U us)
    (Z : Program) (T : ℕ → ℕ) (pc : ℕ) :
    RoundStack.Direct P (actual p c A t x z Z T) ListInvoke.direct pc
      (price p c P time n (cvpBits A t).length) :=
  ReleaseImage.direct fit h (cold_of_perList space pay h hx hu Z T pc)

#print axioms atSource
#print axioms request_eq
#print axioms incoming
#print axioms body_invoice
#print axioms cold_of_perList
#print axioms direct

end CVPRelease.ColdConsumer
