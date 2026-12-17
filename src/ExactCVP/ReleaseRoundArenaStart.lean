import ExactCVP.ReleaseRoundArenaOrigin

/-!
# A placed start for RoundImage with the exact reservation

There are no assumed RAM contents between Ready and the trial loop.
The cache and four-register adapter are run in the given host and the
resulting parameters are recovered at their actual return addresses.
-/
namespace CVPRelease.RoundArena

open CVP.Parameters (Schedule Cost HasRate Fits labels)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open LinftySVP.Algorithm (Program Memory State bits)
open RoundImage (Core Branches)
open GridSwitch (upperBase next)
open TrialTable (coldPairs hotPairs)

variable {m n L a b d w : ℕ} {c : Schedule} {p : Plan} {r : Core m n}
    {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n} {us : List (Coeff n)}
    {z s y : State} {P Z : Program} {T : ℕ → ℕ} {branches : Branches}

/-- z is the table exit, y the boot state. The old table-free pointer
in z is never used as the incoming pointer of a later trial. -/
structure Started (p : Plan) (L : ℕ) (r : Core m n) (z y : State) : Prop
    extends Ledger p L r z.mem where
  start : RoundImage.Start r y.pc y
  source : r.source = y.mem
  wire : ∃ k, WireAt k r.floor r.B r.t r.source

theorem Started.readback (e : Started p L r z y) : TurnTable.read r.source = r.script := by
  obtain ⟨_,tail⟩ := e.start.tail
  rw [e.source]
  exact tail.table.read_eq

/-- The concrete CPU operands for the adapter are bounded by dimensions
and the already computed endpoint width. -/
def Plan.headerWidth (p : Plan) (c : Schedule) : Cost := fun n L => p.width c n L + L + n

theorem Rates.headerWidth {ρ δ : ℝ} (h : Rates p) (fit : Fits c ρ δ) :
    HasRate (p.headerWidth c) 0 :=
  ((h.width fit).add LinkRate.length_rate).add LinkRate.rank_rate

theorem start_of_header (p : Plan) (full : LinearIndependent ℚ A.col)
    (ready : TrialTable.Ready c A t x us z)
    (cache : CacheRun P z s a b (replay A x n).basis t)
    (hd : Header P d s y) (Z : Program) (T : ℕ → ℕ) (w : ℕ) :
    Started p (cvpBits A t).length (model p c A t x z Z T w y.mem) z y := by
  let L := (cvpBits A t).length
  let B := (replay A x n).basis
  let X := (z.mem 131).toNat
  let f := (z.mem 212).toNat
  let R := model p c A t x z Z T w y.mem
  have book : Ledger p L R z.mem := model_ledger p full ready Z T w y.mem
  have out := cache.execution.result
  have live := hd.path.live
  have formed := (hd.path.well_peak (by decide)).1
  have orig := original ready
  obtain ⟨trans,change⟩ := orig.after out hd
  obtain ⟨high,_,_,k,_,wire⟩ := cache_input ready
  have saved : WireAt k R.floor B t y.mem :=
    wire.keep book.frontier
      (fun i lo hi => (hd.same _ (by omega) (by omega)).trans
        (out.low _ (by unfold ColdCache.held; omega)))
      (fun i lo lt => (hd.same _ (by omega) (by omega)).trans (out.high _ (by omega) lt))
  have table : R.TableAt y.mem (z.mem 150).toNat R.script := by
    rw [← book.read]
    exact hd.table (table_after ready.image out)
  have free : y.mem 212 = (R.floor:ℤ) :=
    (hd.same 212 (by decide) (by decide)).trans out.cursor
  have clean : Guest.Clean R.floor y.mem := by
    intro i hi
    have low := table.high.trans (show (z.mem 150).toNat ≤ R.floor by
      have := book.tableEnd
      have := book.frontier
      omega)
    exact (hd.same _ (by omega) (by omega)).trans (out.clean i hi)
  have left : 265 ≤ X := orig.first
  have bound : next B c X ≤ R.floor := orig.last.trans book.frontier
  obtain ⟨lx,ly⟩ := TrialTable.layout B c X
  have size : 2*(cvpBits B t).length ≤ R.width ∧ n ≤ R.width ∧ FilterWidths.width n L ≤ R.width := by
    have le : (cvpBits B t).length ≤ InputBounds.W L + L := ColdCache.wire full t x
    change _ ≤ p.words n L + w ∧ _ ≤ p.words n L + w ∧ _ ≤ p.words n L + w
    unfold Plan.words
    omega
  have data : TurnWinner.Data R.floor R.width R.matrix R.target B t y.mem := by
    change TurnWinner.Data R.floor R.width (y.mem 221).toNat (y.mem 222).toNat B t y.mem
    rw [hd.same 221 (by decide) (by decide),hd.same 222 (by decide) (by decide),
      out.resident.matrixPtr,out.resident.targetPtr,Int.toNat_natCast,Int.toNat_natCast]
    exact hd.data out.resident size.1
  have tags := ready.rows.registers.1.counters.tags
  have label : y.mem 122 = (labels c n:ℤ) :=
    (hd.same 122 (by decide) (by decide)).trans
      ((out.low 122 (by unfold ColdCache.held; decide)).trans tags)
  have small := GridArgs.nested c n
  have sc : bits (y.mem 220) ≤ R.width := by
    rw [hd.same 220 (by decide) (by decide),out.resident.scale]
    exact (CacheRAM.wire_den B t).2.trans (by have := size.1; omega)
  have base : RoundImage.Base R := by
    refine ⟨data,change,trans,left,?_,?_,?_,table.cold,table.hot,label,?_,sc,?_,le_rfl⟩
    · change 265 ≤ upperBase B c X
      omega
    · change X + 2*(coldPairs B c).length ≤ R.floor
      omega
    · exact ly.le.trans bound
    · exact (Setup.size_self (labels c n)).trans (small.2.1.trans (small.2.2.trans size.2.1))
    · intro q hq
      have pair := fraction_widths full t x c q hq
      exact ⟨pair.1.trans size.2.2,pair.2.trans size.2.2⟩
  have tail : RoundImage.Tail R R.script (z.mem 150).toNat y.mem :=
    ⟨⟨fun _ _ => rfl,fun _ _ _ => rfl,rfl⟩,high,book.tableEnd.le.trans book.frontier,table⟩
  exact ⟨book,⟨base,rfl,live,formed,⟨_,tail⟩,free,clean,book.endpoint.ge⟩,rfl,⟨k,saved⟩⟩

/-- Actual prologue plus the exact trial site at offset 244. -/
theorem prepare (p : Plan) (full : LinearIndependent ℚ A.col)
    (ready : TrialTable.Ready c A t x us z)
    (site : Guest.Placed P z.pc (program branches z.pc)) (Z : Program) (T : ℕ → ℕ) (w : ℕ) :
    let L := (cvpBits A t).length
    let B := (replay A x n).basis
    ∃ s y a b, CacheRun P z s a b B t ∧ Header P (p.headerWidth c n L) s y ∧
      Started p L (model p c A t x z Z T w y.mem) z y ∧
      y.pc = z.pc + 244 ∧ Guest.Placed P y.pc (RoundImage.program branches y.pc) := by
  intro L B
  obtain ⟨atCache,atHeader,atRound⟩ := sites site
  obtain ⟨_,a,b,_,entry,_⟩ := cache_input ready
  have rank := (Greedy.replay_represents A x full n).independent
  obtain ⟨s,run⟩ := ColdCache.placed entry rank ready.live atCache
  have book := model_ledger p full ready Z T w s.mem
  have small : (ColdCache.finish (z.mem 212).toNat m n).size ≤ p.width c n L :=
    book.address (Nat.le_add_right _ _)
  have cost : p.headerWidth c n L = p.width c n L + L + n := rfl
  have rows : m ≤ L := book.rows
  obtain ⟨y,hd⟩ := header_run (w := p.headerWidth c n L) run.result.resident
    (by omega) (by omega) (by omega) run.live (P := P) (by rw [run.next]; exact atHeader)
  have loc : y.pc = z.pc+244 := by rw [hd.path.next,run.next]
  have cache : CacheRun P z s a b B t := ⟨atCache,run⟩
  exact ⟨s,y,a,b,cache,hd,start_of_header p full ready cache hd Z T w,loc,
    by rw [loc]; exact atRound⟩

#print axioms Plan.headerWidth
#print axioms Started.readback
#print axioms start_of_header
#print axioms prepare

end CVPRelease.RoundArena
