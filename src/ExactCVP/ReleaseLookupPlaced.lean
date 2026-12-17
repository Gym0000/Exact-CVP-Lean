import ExactCVP.ReleaseLookupTrace

/-!
# One execution at an arbitrary caller PC

The step counts and the two return states are fixed before the caller chooses
a code limit for pricing. The join state is also the start of the search.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Lookup

variable {N b p q t k limit : ℕ} {A : Fin N → ℕ} {w : Window} {m : Memory}
    {P : Program} {s y z : State} {code : Text} {E : Finset ℕ} {post : Memory → Prop}
    {xs : Ticket.Reads}

/-- Exact counts use the search's data-dependent branch and probe sequence. -/
def ticks (A : Fin N → ℕ) (t : ℕ) :=
  Prefix.prefixCost N + (3 + Ticket.ticks (Weights.cumulative A) t)

def reuseTicks (A : Fin N → ℕ) (t : ℕ) := 2 + Ticket.ticks (Weights.cumulative A) t

theorem ticks_le (A : Fin N → ℕ) (t : ℕ) : ticks A t ≤ budget N :=
  Nat.add_le_add_left (Nat.add_le_add_left (Ticket.ticks_le ..) 3) _

theorem reuseTicks_le (A : Fin N → ℕ) (t : ℕ) : reuseTicks A t ≤ reuseBudget N :=
  Nat.add_le_add_left (Ticket.ticks_le ..) 2

theorem lookup_path (hne : 0 < N) (h : Prefix.Layout w p q N)
    (d : Prefix.Descriptor m p q N) (src : WordsAt m p (Prefix.encode (List.ofFn A)))
    (reg : m 203 = (t : ℤ)) (bounded : ∀ i, A i < 2^b)
    (width : b + addressBits N ≤ w.width) (paid : bits (t : ℤ) ≤ w.width) :
    ∃ z, Ticket.Path w (writes q N) lookupText m z (ticks A t) (inputs p A ++ probes q A t) ∧
      Result w p q b A t z := by
  obtain ⟨_, f, r⟩ := build_path hne h d src reg bounded width
  obtain ⟨z, g, ans⟩ := first_path r paid
  exact ⟨z, (widenPath f Finset.subset_union_left).seq
    (widenPath g Finset.subset_union_right), ans⟩

/-- A physical return with the exact path, including ordered loads and actual writes. -/
structure Placed (w : Window) (P : Program) (s z : State) (code : Text) (k limit : ℕ)
    (E : Finset ℕ) (post : Memory → Prop) (xs : Ticket.Reads) : Prop where
  start : s.halted = false
  atPC : At P s.pc (fragment ctl (lowered code) s.pc)
  path : Ticket.Path w E code s.mem z.mem k xs
  steps : k ≤ limit
  pc : z.pc = s.pc + (lowered code).size
  live : z.halted = false
  result : post z.mem
  span : ∀ L, s.pc + (lowered code).size ≤ L → Span w L P s z k

namespace Placed

theorem of_path (f : Ticket.Path w E code s.mem m k xs) (small : k ≤ limit)
    (out : post m) (live : s.halted = false) (placed : At P s.pc (fragment ctl (lowered code) s.pc)) :
    ∃ z, Placed w P s z code k limit E post xs := by
  obtain ⟨z, mem, pc, ok, span⟩ := f.steps s rfl
  exact ⟨z, live, placed, mem.symm ▸ f, small, pc, ok live, mem.symm ▸ out, span P live placed⟩

variable (r : Placed w P s z code k limit E post xs)
include r

theorem returned : run P k s = PMF.pure z := (r.span _ le_rfl).run

theorem trace : Ticket.Executed P E s k xs := r.path.trace P s rfl r.start r.atPC

theorem prefixIn : PrefixIn code s.mem k E := r.path.prefixIn

theorem frame : SameOutside E s.mem z.mem := r.path.frame

theorem during {j : ℕ} (hj : j ≤ k) {v : State} (hv : v ∈ (run P j s).support) :
    SameOutside E s.mem v.mem := r.trace.writes.frame j hj v hv

/-- The prefix bounds use the machine's operand envelope. Elapsed time is
bounded for the actual placement and its absolute jump addresses. -/
theorem charged {L : ℕ} (fits : s.pc + (lowered code).size ≤ L) :
    LinkedBounds.PrefixBounds P s k w.hi (w.width + addressBits (max w.hi L) + 2) ∧
    z.time ≤ s.time + w.unit L * limit := by
  have f := r.span L fits
  exact ⟨f.prefix, f.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ r.steps) _)⟩

theorem toReturned {L : ℕ} (fits : s.pc + (lowered code).size ≤ L) :
    Prefix.Returned w P s L code limit E post k z :=
  ⟨r.steps, r.pc, r.live, r.result, r.frame, r.trace.writes, r.span L fits, (r.charged fits).2⟩

end Placed

/-- The phase boundary retains the old descriptor, both arrays and the total in 25.
The final memory has the new descriptor and the selected index in 20. -/
structure Execution (w : Window) (P : Program) (s z : State) (p q b : ℕ) (A : Fin N → ℕ)
    (t : ℕ) : Prop extends Placed w P s z lookupText (ticks A t) (budget N) (writes q N)
      (Result w p q b A t) (inputs p A ++ probes q A t) where
  phases : ∃ y, Placed w P s y Prefix.prefixText (Prefix.prefixCost N) (Prefix.prefixCost N)
    (Prefix.writes q N) (Built w s.mem p q b A t) (inputs p A) ∧
    Placed w P y z firstSearch (3 + Ticket.ticks (Weights.cumulative A) t)
      (3 + Ticket.budget N) searchWrites (Result w p q b A t) (probes q A t)

/-- No initial clock, peak, scratch, control, answer or table values are assumed. -/
theorem lookup_placed (hne : 0 < N) (h : Prefix.Layout w p q N)
    (d : Prefix.Descriptor s.mem p q N) (src : WordsAt s.mem p (Prefix.encode (List.ofFn A)))
    (reg : s.mem 203 = (t : ℤ)) (bounded : ∀ i, A i < 2^b)
    (width : b + addressBits N ≤ w.width) (paid : bits (t : ℤ) ≤ w.width)
    (live : s.halted = false) (placed : At P s.pc (fragment ctl (lowered lookupText) s.pc)) :
    ∃ z, Execution w P s z p q b A t := by
  obtain ⟨_, f, built⟩ := build_path hne h d src reg bounded width
  obtain ⟨y, pre⟩ := Placed.of_path (post := Built w s.mem p q b A t)
    f le_rfl built live placed.first
  obtain ⟨_, g, ans⟩ := first_path pre.result paid
  have atSearch : At P y.pc (fragment ctl (lowered firstSearch) y.pc) := pre.pc ▸ placed.second
  obtain ⟨z, query⟩ := Placed.of_path (post := Result w p q b A t) g
    (Nat.add_le_add_left (Ticket.ticks_le ..) 3) ans pre.live atSearch
  refine ⟨z, ⟨live, placed, (widenPath pre.path Finset.subset_union_left).seq
    (widenPath query.path Finset.subset_union_right), ticks_le A t, ?_, query.live,
    query.result, ?_⟩, y, pre, query⟩
  · rw [query.pc, pre.pc]
    exact Nat.add_assoc ..
  · intro L fits
    change s.pc + ((lowered Prefix.prefixText).size + (lowered firstSearch).size) ≤ L at fits
    exact (pre.span L (by omega)).join (query.span L (by rw [pre.pc]; omega))

/-- A caller can place a further query anywhere. Its entire write prefix is
restricted to 202, registers 20 through 27 and compiler cell 256. -/
theorem reuse_placed (r : Resident w p q b A s.mem) (reg : s.mem 203 = (t : ℤ))
    (paid : bits (t : ℤ) ≤ w.width) (live : s.halted = false)
    (placed : At P s.pc (fragment ctl (lowered reuseText) s.pc)) :
    ∃ z, Placed w P s z reuseText (reuseTicks A t) (reuseBudget N) reuseWrites
      (Result w p q b A t) (probes q A t) := by
  obtain ⟨_, path, ans⟩ := reuse_path r reg paid
  exact Placed.of_path path (reuseTicks_le A t) ans live placed

end CVPRelease.Lookup
