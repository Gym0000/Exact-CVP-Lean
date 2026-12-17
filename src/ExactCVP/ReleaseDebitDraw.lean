import ExactCVP.ReleaseDebitAgreement

/-! # Selected groups in any enumeration order -/

namespace CVPRelease.Debit

open CVP.BlockSearch BudgetGate
open CVP.Parameters (Schedule)
open TileCount (Rows volume side countBits)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Recombination Truncate Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]
    {L : AddSubgroup E} {n : ℕ} {c : Schedule} {U V : Finset E} {x : E}
    {coord : L ≃+ (Fin n → ℤ)} {φ : Draw (Nat.log 2 #U) n} {order : List (E ⧸ L)}
    {P : Program} {link : Link} {s z : State} {es : List Event} {paid rest : Rows}

/-- Each group contributes the two independent image cardinalities. Equal
pairs at distinct labels remain separate events. The successful credit
consumption equals the full block charge for the actual draw. -/
theorem draw_agreement (enum : order.Perm (selected L coord U φ).toList)
    (h : Online P (drawRequest c coord x U V φ) link s (TileCount.groupRows L U order)
      es paid rest z) :
    (z.mem 136 = 1 ↔ Meter.accept c n #U #V (pairCount coord x U φ)
      (Meter.blocks coord U V φ) = true) ∧
    (z.mem 136 = 1 ↔
      drawPrice coord x U V (#U+#V) 1 (Meter.tile c n) φ ≤ 16*denseBudget c 2 n) ∧
    (z.mem 136 = 1 → s.mem 135 - z.mem 135 =
      ((Meter.tile c n * Meter.blocks coord U V φ : ℕ) : ℤ)) := by
  have bit : z.mem 136 = 1 ↔ Meter.accept c n #U #V (pairCount coord x U φ)
      (Meter.blocks coord U V φ) = true := by
    rw [← TileCount.schedules_selected V enum]
    exact h.meter.1
  refine ⟨bit, bit.trans (Meter.threshold_iff c coord x U V φ), ?_⟩
  intro ok
  obtain ⟨pass, done⟩ := h.meter.2.2.mp ok
  have full := (h.active pass).split.1
  rw [done, List.append_nil] at full
  rw [h.balance.1, h.balance.2.1, ← full, ← TileCount.schedules_selected V enum]
  rfl

/-- For translated input the pair width already bounds the visited group
fields. Here b is the first gate's data width. No count array or separate
bound on either deduplicated image is needed. -/
theorem draw_cost {b p : ℕ} (enum : order.Perm (selected L coord U φ).toList)
    (tr : ∀ y ∈ U, y-x ∈ L) (fit : (drawRequest c coord x U V φ).Fits b)
    (h : Online P (drawRequest c coord x U V φ) link s (TileCount.groupRows L U order)
      es paid rest z) (pc : ∀ a ∈ es, addressBits a.start.pc ≤ p) :
    es.length ≤ #(selected L coord U φ) ∧
    (es.map Event.ticks).sum ≤ es.length * (2*n+33) ∧
    (es.map Event.elapsed).sum ≤ es.length * timeBound n (n+b+10) p := by
  let d := drawRequest c coord x U V φ
  cases pass : d.pass with
  | false => simp [(h.declined pass).1]
  | true =>
    have path := h.active pass
    refine ⟨by rw [← TileCount.groupRows_length enum]; exact path.length_le, path.cost ?_ pc⟩
    intro a ha
    have mem : a.row ∈ TileCount.groupRows L U order := by
      have visited : a.row ∈ es.map Event.row := List.mem_map_of_mem ha
      rw [path.split.2] at visited
      rw [path.split.1]
      exact List.mem_append.mpr ((List.mem_append.mp visited).imp_right List.mem_of_mem_take)
    obtain ⟨u, v⟩ := (TileCount.fields_of_pairs enum tr fit.pairs).rows a.row mem
    have cap : (d.cap - d.total).size ≤ n+10 := by
      apply (Nat.size_le_size (Nat.sub_le ..)).trans
      rw [d.cap_eq, Nat.mul_comm, show 512 = 2^9 from rfl, ← pow_add, Nat.size_pow]
      have le : d.limitExp ≤ n := d.limitExp_le
      omega
    change width d.c d.v a.row (d.cap-d.total) ≤ n+b+10
    have hd : d.c.h.size ≤ b := Nat.size_le.mpr fit.h
    have vd : d.v.size ≤ b := Nat.size_le.mpr fit.v
    have hu := Nat.size_le.mpr u
    have hv := Nat.size_le.mpr v
    unfold width
    omega

#print axioms draw_agreement
#print axioms draw_cost

end CVPRelease.Debit
