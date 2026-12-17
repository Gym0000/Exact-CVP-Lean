import ExactCVP.ReleaseLookupProgram

/-!
# Composition on one physical memory

The prefix builder produces all facts needed at the join. Both search paths
record every indirect load from setup to return, including its value.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Lookup

variable {N b p q t : ℕ} {A : Fin N → ℕ} {w : Window} {m u : Memory}

/-- The actual memory at the join. The old descriptor and exhausted counter
come from the builder, and the ticket survives its write frame. -/
structure Built (w : Window) (m : Memory) (p q b : ℕ) (A : Fin N → ℕ) (t : ℕ)
    (u : Memory) : Prop extends Table w p q b A u where
  built : Prefix.PrefixResult m p q (List.ofFn A) u
  supplied : u 203 = (t : ℤ)

theorem Built.total (r : Built w m p q b A t u) : u 25 = (Weights.total A : ℤ) := by
  rw [r.built.total, sum_eq]

/-- Preprocessing has no hypotheses on the old destination, scratch or output. -/
theorem build_runs (hne : 0 < N) (h : Prefix.Layout w p q N)
    (d : Prefix.Descriptor m p q N) (src : WordsAt m p (Prefix.encode (List.ofFn A)))
    (reg : m 203 = (t : ℤ)) (bounded : ∀ i, A i < 2^b) (width : b + addressBits N ≤ w.width) :
    Runs w Prefix.prefixText m (Prefix.prefixCost N) (Prefix.writes q N) (Built w m p q b A t) := by
  have pass := Prefix.prefix_run (m := m) (p := p) (q := q) (w := w)
    (by simpa only [List.length_ofFn] using h)
    (by simpa only [List.length_ofFn] using d) src (bounded_list bounded)
    ((Nat.le_add_right ..).trans width)
  rw [List.length_ofFn] at pass
  exact pass.result fun _ f r => ⟨table_of_prefix hne h bounded width r, r,
    (h.readOnly f 203 (by decide) (by decide)).trans reg⟩

/-- Complete list of indirect reads in either search, in execution order. -/
def probes (q : ℕ) (A : Fin N → ℕ) (t : ℕ) : Ticket.Reads :=
  Ticket.loadLog q (Weights.cumulative A) (Ticket.visits (Weights.cumulative A) t)

theorem probes_length (q : ℕ) (A : Fin N → ℕ) (t : ℕ) :
    (probes q A t).length ≤ Nat.log 2 N + 1 := by
  rw [probes, Ticket.loadLog, List.length_map]
  exact Ticket.walk_length ..

theorem probes_nodup (q : ℕ) (A : Fin N → ℕ) (t : ℕ) :
    ((probes q A t).map Prod.fst).Nodup :=
  Ticket.distinct_addresses ..

/-- Search starts in the very memory produced by the preceding register operations. -/
theorem search_path (r : Resident w p q b A m) (reg : m 203 = (t : ℤ))
    (cur : m 202 = (t : ℤ)) (paid : bits (t : ℤ) ≤ w.width) :
    ∃ u, Ticket.Path w Ticket.writes Ticket.search m u
      (Ticket.ticks (Weights.cumulative A) t) (probes q A t) ∧ Result w p q b A t u := by
  obtain ⟨u, path, done⟩ := Ticket.search_path (r.toTable.bounds paid) (sorted A) (r.entry cur)
  have fr := path.frame
  have tab := r.toTable.frame (fr.mono (show Ticket.writes ⊆ searchWrites from
    Finset.subset_union_left))
  exact ⟨u, path, ⟨tab, (fr 200 (by simp)).trans r.ptr, (fr 201 (by simp)).trans r.len⟩,
    (fr 203 (by simp)).trans reg, (fr 202 (by simp)).trans cur, done.lower, by simp [done.gap]⟩

/-- From the end of the pass, only the three copies precede the binary probes. -/
theorem first_path (r : Built w m p q b A t u) (paid : bits (t : ℤ) ≤ w.width) :
    ∃ z, Ticket.Path w searchWrites firstSearch u z
      (3 + Ticket.ticks (Weights.cumulative A) t) (probes q A t) ∧ Result w p q b A t z := by
  have d : Prefix.Descriptor u p q N := by
    simpa only [List.length_ofFn] using r.built.desc
  obtain ⟨v, setup, ptr, len, cur⟩ := shuffle_path r.layout d r.built.done.left r.supplied paid
  have ready : Resident w p q b A v := ⟨r.toTable.frame setup.frame, ptr, len⟩
  have reg := (setup.frame 203 (by simp)).trans r.supplied
  obtain ⟨z, path, ans⟩ := search_path ready reg cur paid
  exact ⟨z, setup.seq (widenPath path Finset.subset_union_left), ans⟩

/-- Nothing in the old scratch or ticket register is needed to start another call. -/
theorem reuse_path (r : Resident w p q b A m) (reg : m 203 = (t : ℤ))
    (paid : bits (t : ℤ) ≤ w.width) :
    ∃ z, Ticket.Path w reuseWrites reuseText m z
      (2 + Ticket.ticks (Weights.cumulative A) t) (probes q A t) ∧ Result w p q b A t z := by
  obtain ⟨v, setup, cur⟩ := refresh_path r.layout.room reg paid
  have f := setup.frame
  have ready : Resident w p q b A v :=
    ⟨r.toTable.frame (f.mono reuse_subset), (f 200 (by simp)).trans r.ptr,
      (f 201 (by simp)).trans r.len⟩
  obtain ⟨z, path, ans⟩ := search_path ready ((f 203 (by simp)).trans reg) cur paid
  exact ⟨z, setup.seq (widenPath path (Finset.subset_insert ..)), ans⟩

theorem first_runs (r : Built w m p q b A t u) (paid : bits (t : ℤ) ≤ w.width) :
    Runs w firstSearch u (3 + Ticket.budget N) searchWrites (Result w p q b A t) := by
  obtain ⟨_, path, ans⟩ := first_path r paid
  exact path.runs (Nat.add_le_add_left (Ticket.ticks_le ..) 3) ans

/-- A single returning execution, including the actual write prefix and the final frame. -/
theorem lookup_runs (hne : 0 < N) (h : Prefix.Layout w p q N)
    (d : Prefix.Descriptor m p q N) (src : WordsAt m p (Prefix.encode (List.ofFn A)))
    (reg : m 203 = (t : ℤ)) (bounded : ∀ i, A i < 2^b)
    (width : b + addressBits N ≤ w.width) (paid : bits (t : ℤ) ≤ w.width) :
    Runs w lookupText m (budget N) (writes q N) (Result w p q b A t) :=
  (build_runs hne h d src reg bounded width).seq fun _ _ r => first_runs r paid

/-- Subsequent calls pay for two setup instructions and a logarithmic search. -/
theorem reuse_runs (r : Resident w p q b A m) (reg : m 203 = (t : ℤ))
    (paid : bits (t : ℤ) ≤ w.width) :
    Runs w reuseText m (reuseBudget N) reuseWrites (Result w p q b A t) := by
  obtain ⟨_, path, ans⟩ := reuse_path r reg paid
  exact path.runs (Nat.add_le_add_left (Ticket.ticks_le ..) 2) ans

/-- A previous result directly supplies the reusable invariant. The update here
models the caller providing a new input in 203, before the two charged setup instructions. -/
theorem Result.again (r : Result w p q b A t u) (next : ℕ)
    (paid : bits (next : ℤ) ≤ w.width) :
    Runs w reuseText (u.update 203 (next : ℤ)) (reuseBudget N) reuseWrites
      (Result w p q b A next) :=
  reuse_runs (r.toResident.withTicket next) (by simp) paid

/-- For a valid ticket the input width follows from the weight bound alone. -/
theorem lookup_valid (hne : 0 < N) (h : Prefix.Layout w p q N)
    (d : Prefix.Descriptor m p q N) (src : WordsAt m p (Prefix.encode (List.ofFn A)))
    (reg : m 203 = (t : ℤ)) (bounded : ∀ i, A i < 2^b)
    (width : b + addressBits N ≤ w.width) (ht : t < Weights.total A) :
    Runs w lookupText m (budget N) (writes q N) (fun u =>
      Result w p q b A t u ∧ u 20 = ((Weights.ticket A ⟨t, ht⟩).val : ℤ) ∧
      u 20 = ((Weights.Pure.ticket A ⟨t, by rwa [Weights.Pure.total_eq]⟩).val : ℤ)) :=
  (lookup_runs hne h d src reg bounded width ((valid_ticket_bits bounded ht).trans width)).result
    fun _ _ r => ⟨r, r.ticket ht, r.pure_ticket _⟩

end CVPRelease.Lookup
