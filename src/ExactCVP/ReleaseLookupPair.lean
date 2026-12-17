import ExactCVP.ReleaseLookupPhysical

/-!
# Two charged tickets in one caller program

An example of reuse without a caller intervention. Register 204 supplies the
second ticket. On return from the first query its search gap in 22 is zero,
so two additions install the new ticket in 203 and 202. Register 204 survives.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Lookup

def relay : Ops := [.add r[203] r[204] r[22], .add r[202] r[203] r[22]]
def nextText : Text := .seq (block relay) Ticket.search
def pairText : Text := .seq lookupText nextText
def nextWrites : Finset ℕ := insert 203 reuseWrites

theorem pair_clean : coinFree (lowered pairText) = true := rfl

theorem pair_size : (lowered pairText).size = 63 := rfl

variable {N b p q t next : ℕ} {A : Fin N → ℕ} {w : Window} {m u : Memory}
    {P : Program} {s : State}

/-- The new input is read at its charged width. The zero in 22 is a proved
output of the previous call, independent of its success or failure. -/
theorem next_path (r : Result w p q b A t m) (reg : m 204 = (next : ℤ))
    (paid : bits (next : ℤ) ≤ w.width) :
    ∃ z, Ticket.Path w nextWrites nextText m z (reuseTicks A next) (probes q A next) ∧
      Result w p q b A next z := by
  have room : 256 < w.hi := r.layout.room
  have wide : addressBits next ≤ (w.env 0).width := data_word paid
  have safe : safeBlock w relay m := by
    simp [relay, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, r.closed, reg, wide, show bits (0 : ℤ) = 0 from rfl]
    omega
  have written : writesIn nextWrites relay m := by
    simp [relay, writesIn, Named.Op.lower, Op.writeAddress, nextWrites]
  let v := evalBlock relay m
  have move : Ticket.Path w nextWrites (block relay) m v 2 [] := Ticket.Path.block relay safe written
  have hp := r.layout.src
  have hq := r.layout.dst
  have tab : Table w p q b A v := by
    apply r.toResident.toTable.preserve <;> intro i <;> apply move.frame <;>
      simp only [nextWrites, Finset.mem_insert, mem_reuseWrites] <;> omega
  have ready : Resident w p q b A v :=
    ⟨tab, (move.frame 200 (by simp [nextWrites])).trans r.ptr,
      (move.frame 201 (by simp [nextWrites])).trans r.len⟩
  have regs : v 203 = (next : ℤ) ∧ v 202 = (next : ℤ) := by
    simp [v, relay, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, reg, r.closed]
  obtain ⟨z, path, ans⟩ := search_path ready regs.1 regs.2 paid
  have sub : Ticket.writes ⊆ nextWrites :=
    Finset.Subset.trans (Finset.subset_insert ..) (Finset.subset_insert ..)
  exact ⟨z, move.seq (widenPath path sub), ans⟩

theorem keep_next (h : Prefix.Layout w p q N) (fr : SameOutside (writes q N) m u)
    (reg : m 204 = (next : ℤ)) : u 204 = (next : ℤ) := by
  have := h.dst
  exact (fr 204 (by rw [mem_writes]; omega)).trans reg

/-- One build, two searches. The additional cost is exactly the reusable
budget. There is no modification of the memory between the two fragments. -/
theorem pair_runs (hne : 0 < N) (h : Prefix.Layout w p q N)
    (d : Prefix.Descriptor m p q N) (src : WordsAt m p (Prefix.encode (List.ofFn A)))
    (reg : m 203 = (t : ℤ)) (reg' : m 204 = (next : ℤ)) (bounded : ∀ i, A i < 2^b)
    (width : b + addressBits N ≤ w.width) (paid : bits (t : ℤ) ≤ w.width)
    (paid' : bits (next : ℤ) ≤ w.width) :
    Runs w pairText m (budget N + reuseBudget N) (writes q N ∪ nextWrites)
      (Result w p q b A next) := by
  apply (lookup_runs hne h d src reg bounded width paid).seq
  intro u fr r
  obtain ⟨_, path, ans⟩ := next_path r (keep_next h fr reg') paid'
  exact path.runs (reuseTicks_le ..) ans

/-- Same program and clock, with an observable answer at each return PC.
The second phase includes the two register writes and only midpoint reads. -/
theorem pair_placed (hne : 0 < N) (h : Prefix.Layout w p q N)
    (d : Prefix.Descriptor s.mem p q N) (src : WordsAt s.mem p (Prefix.encode (List.ofFn A)))
    (reg : s.mem 203 = (t : ℤ)) (reg' : s.mem 204 = (next : ℤ))
    (bounded : ∀ i, A i < 2^b) (width : b + addressBits N ≤ w.width)
    (paid : bits (t : ℤ) ≤ w.width) (paid' : bits (next : ℤ) ≤ w.width)
    (live : s.halted = false) (placed : At P s.pc (fragment ctl (lowered pairText) s.pc)) :
    ∃ y z, Execution w P s y p q b A t ∧
      Placed w P y z nextText (reuseTicks A next) (reuseBudget N) nextWrites
        (Result w p q b A next) (probes q A next) ∧
      Placed w P s z pairText (ticks A t + reuseTicks A next) (budget N + reuseBudget N)
        (writes q N ∪ nextWrites) (Result w p q b A next)
        ((inputs p A ++ probes q A t) ++ probes q A next) := by
  obtain ⟨y, first⟩ := lookup_placed hne h d src reg bounded width paid live placed.first
  obtain ⟨_, path, ans⟩ := next_path first.result (keep_next h first.toPlaced.frame reg') paid'
  have atNext : At P y.pc (fragment ctl (lowered nextText) y.pc) := first.pc ▸ placed.second
  obtain ⟨z, second⟩ := Placed.of_path (post := Result w p q b A next)
    path (reuseTicks_le ..) ans first.live atNext
  refine ⟨y, z, first, second, live, placed,
    (widenPath first.path Finset.subset_union_left).seq
      (widenPath second.path Finset.subset_union_right),
    Nat.add_le_add first.steps second.steps, ?_, second.live, second.result, ?_⟩
  · rw [second.pc, first.pc]
    exact Nat.add_assoc ..
  · intro L fits
    change s.pc + ((lowered lookupText).size + (lowered nextText).size) ≤ L at fits
    exact (first.span L (by omega)).join (second.span L (by rw [first.pc]; omega))

end CVPRelease.Lookup
