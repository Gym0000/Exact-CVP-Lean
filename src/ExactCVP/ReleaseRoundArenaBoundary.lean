import ExactCVP.ReleaseRoundArenaPath

/-! # Boundary clients of the same allocation plan -/
namespace CVPRelease.RoundArena.Boundary

open CVP.Parameters (Cost Schedule HasRate Fits)
open RoundImage (Core Branches)
open LinftySVP.Algorithm (Memory Program State run)
open TurnTable (requests fallback)
open LinkRate (rank_rate length_rate const_rate mul_zero_rate)

variable {m n L F h : ℕ} {r : Core m n} {u : Memory} {p : Plan} {c : Schedule}
    {rs : List TurnTable.Request} {ρ δ : ℝ}

/-- Neither an empty cold filter nor a zero-rank fallback removes its
descriptor. Exactly one cache precedes it. -/
theorem empty_cold (book : Ledger p L r u) (empty : r.refs.xs.length = 0) :
    TurnTable.read u = [fallback] ∧ (u 151).toNat = 1 ∧
    r.charge r.script = n ∧ r.top = ColdCache.finish (u 212).toNat m n + n ∧
    r.top.size ≤ p.width r.c n L := by
  have cost := book.chronological.2
  rw [empty,Nat.zero_mul,Nat.zero_mul,Nat.zero_add,Nat.add_zero] at cost
  have eq : r.script = [fallback] := by
    rw [RoundImage.Core.script,empty,TurnTable.no_cold]
  exact ⟨book.read.trans eq,by rw [book.length,eq]; rfl,cost,
    by rw [book.endpoint,cost,book.cache],book.bits⟩

theorem empty_hot (book : Ledger p L r u) (empty : r.refs.ys.length = 0) :
    TurnTable.read u = (List.range r.refs.xs.length).map (TurnTable.direct r.refs.X) ++ [fallback] ∧
    (u 151).toNat = r.refs.xs.length+1 ∧
    r.top = r.floor + (r.refs.xs.length * (38+p.cold n L) + n) := by
  have cost := book.chronological.2
  rw [empty,Nat.zero_mul,Nat.mul_zero,Nat.add_zero] at cost
  refine ⟨?_,?_,?_⟩
  · rw [book.read,RoundImage.Core.script,empty,TurnTable.no_hot]
  · rw [book.length,book.count,empty,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
  · rw [book.endpoint,cost]; rfl

theorem no_repetition (X a Y b : ℕ) (p : Plan) (c : Schedule) (n L : ℕ) :
    ((requests X a Y b 0).map (TrialFold.fee (p.fees c n L))).sum =
      a * p.direct n L + n := by
  have eq := TrialFold.prices (p.fees c n L) X a Y b 0
  have last : (p.fees c n L).done = 0 := rfl
  rw [TrialFold.bill,last,Nat.zero_mul,Nat.mul_zero,Nat.mul_zero,Nat.add_zero,
    Nat.add_zero,Nat.add_zero] at eq
  exact eq

/-- Equal bases, two direct requests, one zero, twelve hot visits.
Each of those twelve pays the hot list increment twice. -/
theorem multiplicity (p : Plan) (c : Schedule) (n L : ℕ) :
    let rs := requests 300 2 300 2 3
    rs.length = 15 ∧
    (rs.map (TrialFold.fee (p.fees c n L))).sum =
      2 * (38 + p.cold n L) + n +
        12 * (38 + setup n L + 18 + 8 + 4 + OrientRate.G c p.B n L) + 24 * p.hot n L := by
  intro rs
  have eq := TrialFold.prices (p.fees c n L) 300 2 300 2 3
  change (rs.map _).sum + _ = _ at eq
  have last : (p.fees c n L).done = 0 := rfl
  rw [last,Nat.add_zero] at eq
  refine ⟨by decide,?_⟩
  rw [eq,TrialFold.bill,fees_eq]
  dsimp only
  omega

theorem zero_dimension (f : ℕ) :
    ColdCache.finish f 0 0 = f+1 ∧
    HotSetup.cursor true f 0 0 = f+6 ∧ firstBase f 0 0 = f+62 ∧
    secondBase (firstBase f 0 0) + guard = f+74 := by
  rw [ColdCache.finish_eq,cursor_eq,secondBase,firstBase,prepared_eq]
  unfold setup guard
  omega

/-- A rectangular instance checks the reused residual area. -/
theorem rectangle : ColdCache.finish 300 3 2 = 329 ∧
    HotSetup.cursor true 338 3 2 = 461 ∧ firstBase 300 3 2 = 479 ∧
    secondBase (firstBase 300 3 2 + 10) = 497 := by
  rw [ColdCache.finish_eq,cursor_eq,firstBase,prepared_eq]
  decide

/-- A stale width from before either push would be one bit too small. -/
theorem carry :
    (474:ℕ).size = 9 ∧ (474+38:ℕ).size = 10 ∧ firstBase 474 0 0 = 536 ∧
    (firstBase 474 0 0 + 480).size = 10 ∧
    (secondBase (firstBase 474 0 0 + 480)).size = 11 := by
  rw [firstBase,prepared_eq]
  decide

/-- At the public dimension with both list grants exhausted, one more
cell beyond the guarded search allowance would exceed the visit. -/
theorem full_grants (p : Plan) (c : Schedule) (F n L : ℕ) :
    let g := firstBase F L n + p.hot n L
    let h := secondBase g + p.hot n L
    let last := h + 4 + OrientRate.G c p.B n L
    last = F + (p.fees c n L).trial ∧ F + (p.fees c n L).trial < last + 1 := by
  dsimp only
  rw [secondBase,firstBase,prepared_eq,fees_eq]
  dsimp only
  omega

theorem split_guard (w : Final p L r rs F h) (q : OrientFork.Request m n)
    (eq : q.F = h+1) (data : Data p L r q) :
    Paired p L r rs F (OrientLink.limit q) (OrientLink.limit q + 3) ∧
    ∀ (s y : State) (Z : Program) row, OrientLink.Return q Z s row y →
      s.mem h = u 257 → y.mem h = u 257 := by
  have pad : Advances h guard q.F := by rw [eq]; unfold Advances guard; omega
  have search := w.search pad data.inputs
  have tail := search.tail
  rw [show h+guard-q.F = 3 by unfold guard; omega] at tail
  exact ⟨tail,fun _ _ _ _ out => search.saved_link out le_rfl (by omega)⟩

/-- A real, empty orientation request still has a defined maximum
endpoint. The raw address may be arbitrarily large. -/
theorem flat_search {r : Core 0 0} (w : Final p L r rs F h) (wire : 4 ≤ p.B 0 L) :
    let q := OrientRate.Boundary.flat r.c (h+4) 0 0
    Search p L r rs F h q ∧
    OrientLink.limit q + r.charge rs ≤ r.top ∧
    (OrientLink.limit q).size ≤ p.width r.c 0 L := by
  intro q
  have data : OrientRate.Inputs q (p.B 0 L) (JoinEnvelope.warmSize r.c 0 L) := by
    refine ⟨Nat.zero_le _,?_,?_,Nat.zero_le _,Nat.zero_le _⟩
    · rw [Wire.cvpBits_zero_rows_length]
      exact wire
    · rw [OrientRate.Boundary.flat_width]
      exact Nat.zero_le _
  have search := w.search (q := q) ⟨Nat.le_add_right ..,le_rfl⟩ data
  exact ⟨search,search.used.remaining,search.used.bits⟩

/-- An exponent quadratic in rank is legal for an increment. Neither
the value nor its growth is used as a rate-zero factor. -/
def large : Plan :=
  ⟨fun n _ => Nat.pow 2 (n*n), fun n L => Nat.pow 2 (n*L + 17), fun n L => n+L+4⟩

theorem large_rates : Rates large := by
  constructor
  · change HasRate (fun n _ => (2^(n*n) : ℕ).size) 0
    simp only [Nat.size_pow]
    exact (mul_zero_rate rank_rate rank_rate).add (const_rate 1)
  · change HasRate (fun n L => (2^(n*L+17) : ℕ).size) 0
    simp only [Nat.size_pow]
    exact ((mul_zero_rate rank_rate length_rate).add (const_rate 17)).add (const_rate 1)
  · exact (rank_rate.add length_rate).add (const_rate 4)

theorem large_width (fit : Fits c ρ δ) : HasRate (large.width c) 0 :=
  large_rates.width fit

/-- Both the leading and trailing host fragments are arbitrary. -/
theorem relocate (pre post : Program) (b : Branches) :
    let P := pre ++ (program b pre.length ++ post)
    Guest.Placed P (pre.length+239) (headerCode (pre.length+239)) ∧
    Guest.Placed P (pre.length+244) (RoundImage.program b (pre.length+244)) := by
  intro P
  have here : Guest.Placed P pre.length (program b pre.length) := by
    intro i hi
    unfold P
    rw [List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,
      List.getElem?_append_left hi]
  exact (sites here).2

#print axioms empty_cold
#print axioms empty_hot
#print axioms no_repetition
#print axioms multiplicity
#print axioms zero_dimension
#print axioms rectangle
#print axioms carry
#print axioms full_grants
#print axioms split_guard
#print axioms flat_search
#print axioms large
#print axioms large_width
#print axioms relocate

end CVPRelease.RoundArena.Boundary
