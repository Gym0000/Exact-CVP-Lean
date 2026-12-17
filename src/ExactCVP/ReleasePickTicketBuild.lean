import ExactCVP.ReleasePickTicketSuffix

/-!
# Optional first call from an array of materialized weights

This separate text does the one-time prefix pass. Register 217 supplies the
address of the raw weights. The cumulative destination is the usual input 210.
All later calls can use just `pickText`.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.PickTicket

open Weights.Pure (total firstAccepted drawBits word)
variable {n base src r T : ℕ} {w : Window} {m u : Memory}
  {A : Fin n → ℕ} {i₀ : Fin n} {x : Weights.FlatTape (total A) r}
variable {P : Program} {s z v : State}

variable {p : ℕ}

/-- Prepare the prefix library's private descriptor from user registers. -/
def install : Ops :=
  [.const r[20] 0, .add r[200] r[217] r[20], .add r[201] r[210] r[20],
    .add r[202] r[211] r[20]]

def buildText : Text := .seq (block install) Prefix.prefixText
def buildThenPick : Text := .seq buildText pickText

theorem build_size : (lowered buildThenPick).size = 94 := rfl
theorem build_clean : coinFree (lowered buildThenPick) = true := rfl

/-- The builder additionally writes the destination array. -/
def buildWrites (base n : ℕ) := writes ∪ rg base n

theorem prefix_subset (base n : ℕ) : Prefix.writes base n ⊆ buildWrites base n := by
  intro a ha
  rw [Prefix.mem_writes] at ha
  simp only [buildWrites, Finset.mem_union, mem_writes, mem_rg]
  omega

theorem install_path (layout : Prefix.Layout w p base n)
    (raw : m 217 = (p : ℤ)) (ptr : m 210 = (base : ℤ)) (len : m 211 = (n : ℤ)) :
    ∃ u, Ticket.Path w writes (block install) m u 4 [] ∧ Prefix.Descriptor u p base n := by
  have room : 256 < w.hi := layout.room
  have h₁ := layout.readEnd
  have h₂ := layout.writeEnd
  have wp : addressBits p ≤ (w.env 0).width := address_word (by omega)
  have wq : addressBits base ≤ (w.env 0).width := address_word (by omega)
  have wn : addressBits n ≤ (w.env 0).width := address_word layout.count
  have safe : safeBlock w install m := by
    simp [install, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, raw, ptr, len,
      show bits (0 : ℤ) = 0 from rfl]
    omega
  have wr : writesIn writes install m := by
    simp [install, writesIn, Named.Op.lower, Op.writeAddress]
  refine ⟨_, Ticket.Path.block install safe wr, ?_⟩
  constructor <;> simp [install, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
    raw, ptr, len]

private theorem prefix_path (layout : Prefix.Layout w p base n)
    (d : Prefix.Descriptor m p base n) (src : WordsAt m p (Prefix.encode (List.ofFn A)))
    (width : (total A).size ≤ w.width) :
    ∃ u, Ticket.Path w (Prefix.writes base n) Prefix.prefixText m u (Prefix.prefixCost n)
      (Lookup.inputs p A) ∧ Prefix.PrefixResult m p base (List.ofFn A) u := by
  have small (i : Fin n) : A i < 2^w.width := by
    have le : A i ≤ Weights.cumulative A i := Nat.le_add_left ..
    apply Nat.size_le.mp
    exact (Nat.size_le_size (le.trans ((Weights.cumulative_le_total A i).trans_eq
      (Weights.Pure.total_eq A).symm))).trans width
  have l : Prefix.Layout w p base (List.ofFn A).length := by simpa only [List.length_ofFn]
  have de : Prefix.Descriptor m p base (List.ofFn A).length := by simpa only [List.length_ofFn]
  have trace := Lookup.Pass.path l de src (Lookup.bounded_list small) le_rfl
  have run := Prefix.prefix_run l de src (Lookup.bounded_list small) le_rfl
  rw [List.length_ofFn, Lookup.Pass.reads_eq] at trace
  rw [List.length_ofFn] at run
  obtain ⟨u, f⟩ := trace
  obtain ⟨v, _, g, bound, out, _⟩ := run
  exact ⟨u, f, Lookup.Pass.same_memory g f.steps bound ▸ out⟩

/-- No assumptions on the old contents of the destination, the private
descriptor, the total, the output words or any other scratch cell. -/
theorem build_path (b : Bounds w base n src r (total A)) (layout : Prefix.Layout w p base n)
    (sep : apart base n src (r * Nat.clog 2 (total A))) (raw : m 217 = (p : ℤ))
    (weights : WordsAt m p (Prefix.encode (List.ofFn A))) (req : Request m base src n r i₀ x) :
    ∃ u, Ticket.Path w (buildWrites base n) buildText m u (4 + Prefix.prefixCost n)
        (Lookup.inputs p A) ∧ Entry u base src A i₀ x := by
  obtain ⟨v, f, d⟩ := install_path layout raw req.ptr req.len
  have data : WordsAt v p (Prefix.encode (List.ofFn A)) :=
    fun i => (f.frame _ (high_out (by have := layout.src; omega))).trans (weights i)
  obtain ⟨u, g, built⟩ := prefix_path layout d data b.totalBits
  have path : Ticket.Path w (buildWrites base n) buildText m u (4 + Prefix.prefixCost n)
      (Lookup.inputs p A) :=
    (Lookup.widenPath f Finset.subset_union_left).seq (Lookup.widenPath g (prefix_subset ..))
  have bankWord (a : ℕ) (ha : 210 ≤ a) (hb : a ≤ 214) : u a = m a := by
    apply path.frame
    have := layout.dst
    simp only [buildWrites, Finset.mem_union, mem_writes, mem_rg]
    omega
  refine ⟨u, path, entry_of_prefix built ⟨(bankWord 210 le_rfl (by decide)).trans req.ptr,
    (bankWord 211 (by decide) (by decide)).trans req.len,
    (bankWord 212 (by decide) (by decide)).trans req.count,
    (bankWord 213 (by decide) (by decide)).trans req.start,
    (bankWord 214 (by decide) le_rfl).trans req.fallback, ?_⟩⟩
  intro j
  refine (path.frame _ ?_).trans (req.tape j)
  have hi : j.val < r * Nat.clog 2 (total A) := by simpa using j.isLt
  have away := b.tapeAway j.val hi
  rw [mem_writes] at away
  unfold apart at sep
  simp only [buildWrites, Finset.mem_union, mem_writes, mem_rg]
  omega

/-- Join the two calls at the actual returned memory. -/
theorem build_then_pick (pos : 0 < total A) (b : Bounds w base n src r (total A))
    (layout : Prefix.Layout w p base n) (sep : apart base n src (r * Nat.clog 2 (total A)))
    (raw : m 217 = (p : ℤ)) (weights : WordsAt m p (Prefix.encode (List.ofFn A)))
    (req : Request m base src n r i₀ x) :
    Runs w buildThenPick m (4 + Prefix.prefixCost n + budget n (total A) r)
      (buildWrites base n) (Result base src A i₀ x) := by
  obtain ⟨_, f, e⟩ := build_path b layout sep raw weights req
  obtain ⟨_, g, out⟩ := pick_path pos b e
  exact (f.seq (Lookup.widenPath g Finset.subset_union_left)).runs
    (Nat.add_le_add_left (ticks_le A x) _) out

/-- One initial pass, followed by the exact draw trace, at arbitrary placement.
The boundary state also supports the standalone query contract. -/
theorem build_then_placed (pos : 0 < total A) (b : Bounds w base n src r (total A))
    (layout : Prefix.Layout w p base n) (sep : apart base n src (r * Nat.clog 2 (total A)))
    (raw : s.mem 217 = (p : ℤ)) (weights : WordsAt s.mem p (Prefix.encode (List.ofFn A)))
    (req : Request s.mem base src n r i₀ x) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered buildThenPick) s.pc)) :
    ∃ y z, Lookup.Placed w P s y buildText (4 + Prefix.prefixCost n)
        (4 + Prefix.prefixCost n) (buildWrites base n) (fun m => Entry m base src A i₀ x)
        (Lookup.inputs p A) ∧
      Execution w P y z base src A i₀ x ∧
      Ticket.Executed P (buildWrites base n) s (4 + Prefix.prefixCost n + ticks A x)
        (Lookup.inputs p A ++ reads base src A x) ∧
      Span w (s.pc + 94) P s z (4 + Prefix.prefixCost n + ticks A x) := by
  obtain ⟨_, f, e⟩ := build_path b layout sep raw weights req
  obtain ⟨y, pass⟩ := Lookup.Placed.of_path (post := fun m => Entry m base src A i₀ x)
    f le_rfl e live code.first
  have atPick : At P y.pc (fragment ctl (lowered pickText) y.pc) := pass.pc ▸ code.second
  obtain ⟨z, draw⟩ := pick_placed pos b pass.result pass.live atPick
  have joined := pass.path.seq (Lookup.widenPath draw.path Finset.subset_union_left)
  refine ⟨y, z, pass, draw, joined.trace P s rfl live code, ?_⟩
  apply (pass.span (s.pc + 94) (Nat.add_le_add_left (by decide) _)).join
  apply draw.span
  rw [pass.pc, Nat.add_assoc]
  exact le_rfl

#print axioms buildThenPick
#print axioms build_path
#print axioms build_then_pick
#print axioms build_then_placed

end CVPRelease.PickTicket
