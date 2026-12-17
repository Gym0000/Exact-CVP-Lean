import ExactCVP.ReleaseRisePriceUniform

/-! # Physical inputs and typed observations for callers -/

namespace CVPRelease.RisePrice

open RiseLoop
open LinftySVP.Algorithm (Program Memory State bits)
open LinftySVP.Algorithm.Structured (At)
open RSA.RAM.Lib (WordsAt)
open ScalarBounds (signedBits)
open SpineLaw (Table confidence)
open SpineBudget (localRank residual rowLimit)

variable {m n d b unit g j : ℕ} {x : Input m n} {P body : Program}
  {entry u : State} {xs : Table} {v : Memory} {hj : j+1 < x.frames.length}

/-- Alternative source of the field maximum from the live cache and
the two signed words of the first physical record. -/
theorem inputBits_of_memory (h : Start x entry)
    (resident : Edge.RegionFits entry.mem x.a (CacheRAM.cells n) b)
    (num : signedBits (entry.mem (x.d+1)) ≤ b+1)
    (den : signedBits (entry.mem (x.d+2)) ≤ b+1) :
    WindowStep.inputBits x.cache x.seed ≤ b := by
  have cache := h.output.cache
  have scalar : bits x.cache.denominator ≤ b := by
    rw [← cache.den,CacheRAM.denominator,CacheRAM.predecessors,CacheRAM.diagonals,
      CacheRAM.targets, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]
    exact resident _ (by unfold CacheRAM.cells; omega)
  obtain ⟨_,hn,hd,_⟩ := SpineRAM.row_fields (h.output.rows 0 x.length.1)
  change entry.mem (x.d+1) = x.seed.num at hn
  change entry.mem (x.d+2) = x.seed.den at hd
  rw [hn,signed_eq] at num
  rw [hd,signed_eq] at den
  exact max_le (AdjCheck.cacheBits_region cache resident)
    (max_le scalar (max_le (Nat.le_of_succ_le_succ num) (Nat.le_of_succ_le_succ den)))

/-- The active slot reads the counted physical row table of the projected
build, with its dependent local dimension and its actual row order. -/
theorem typed (a : Active x d b g j hj xs u) (r : Request x P entry unit j hj xs u) :
    let f := x.frames[j+1]
    let l := localRank x.A f
    let ys := readRows l u.mem
    l = childRank u.mem ∧ l ≤ residual n d ∧
    ys ∈ (RecPlan.build RecPlan.fair n (confidence n) (Projector.image x.A f.start)
      (RationalChart.projectOff x.A f.start x.t) f.variance).support ∧
    SpineLaw.erase ys = xs ∧ ys.length = (u.mem 168).toNat ∧ ys.length ≤ rowLimit n d ∧
    WordsAt u.mem (base u.mem) (ForestArgs.rowWords ys) ∧
    base u.mem + (ForestArgs.rowWords ys).length ≤ free u.mem := by
  intro f l ys
  have sup := a.supported
  have eq : l = f.remaining := sup.typed.dimension
  have width : SpineLaw.Width l xs := by rw [eq]; exact sup.typed.width
  have read : ys = SpineLaw.read l xs := r.bank.table.readback width
  have len : ys.length = xs.length := by rw [read, SpineLaw.read, List.length_map]
  refine ⟨eq.trans a.rank.symm,eq.trans_le sup.rank,?_,?_,len.trans a.count.symm,
    len.trans_le sup.rows,?_,?_⟩
  · rw [read]; exact sup.typed.supported
  · rw [read,SpineLaw.erase_read width]
  · rw [read]; exact (r.bank.table.typed width).1
  · rw [ForestArgs.rowWords_length,len]
    exact (r.bank.table.typed width).2

/-- All six stored words at every position are small, even for an
unreduced record zero used to reconstruct a later target. -/
theorem record_le (c : Conditions x entry d b)
    (rows : SpineRAM.Stored v x.d x.seed x.frames) (i : ℕ) (hi : i < x.frames.length)
    (k : ℕ) (hk : k < 6) :
    signedBits (v (SpineRAM.top x.d i + k)) ≤ wordBits b ∧
    (SpineRAM.top x.d i + k).size ≤ b := by
  have sc := c.start.schedule
  have context := sc.ctx hi
  have raw := sc.fields i hi
  have large := work_le c.bounds.rank c.fields
  unfold SpineRise.width at large
  rw [Nat.pow_eq] at large
  have start := (Setup.size_self _).trans context.bounded
  have cut := (Setup.size_self _).trans (x.frames[i].cut_le.trans context.budget)
  have idx := (Setup.size_self _).trans (SpineRise.index_le (sc.index hi).2)
  obtain ⟨a,num,den,index,removed,flag⟩ := SpineRAM.row_fields (rows i hi)
  have ptr : SpineRAM.top x.d i + k ≤ x.firstFree := by
    unfold Input.firstFree SpineRAM.top
    omega
  refine ⟨?_,(Nat.size_le_size ptr).trans c.bounds.first⟩
  have := raw.num
  have := raw.den
  rw [signed_eq,wordBits]
  interval_cases k
  · simp only [Nat.add_zero,a,Setup.bits_nat]; omega
  · rw [num]; omega
  · rw [den]; omega
  · rw [index,Setup.bits_nat]; omega
  · rw [removed,Setup.bits_nat]; omega
  · rw [flag]; split
    · rw [show bits 0 = 0 by decide]; omega
    · rw [show bits 1 = 1 by decide]; omega

/-- The host can supply one binary length for both absolute placement
and the entire linked body. -/
theorem placement {pc : ℕ} (site : At P pc (program body pc)) :
    donePC body pc ≤ P.length ∧ pc.size ≤ P.length.size ∧ body.length.size ≤ P.length.size := by
  have lt : 76 + body.length < (program body pc).length := by rw [program_length]; omega
  have endAt : pc + 77 + body.length ≤ P.length := by
    by_contra! bad
    have eq := site _ lt
    rw [List.getElem?_eq_none (by omega)] at eq
    exact (Nat.not_le.mpr lt) (List.getElem?_eq_none_iff.mp eq.symm)
  rw [return_address,program_length]
  exact ⟨by omega,Nat.size_le_size (by omega),Nat.size_le_size (by omega)⟩

#print axioms inputBits_of_memory
#print axioms typed
#print axioms record_le
#print axioms placement
end CVPRelease.RisePrice
