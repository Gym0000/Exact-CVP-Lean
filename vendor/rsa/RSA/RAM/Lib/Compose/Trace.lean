module

public import RSA.RAM.Lib.Compose.Memory

/-! Composition of actual write prefixes and bounded returning fragments. -/

public section

namespace RSA.RAM.Lib.Compose

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.Machine.Primitives (coinFree)

theorem writePrefix_mono {P : Program} {s : State} {k : ℕ} {E F : Finset ℕ}
    (h : WritePrefix P s k E) (sub : E ⊆ F) : WritePrefix P s k F :=
  fun j hj u hu live i fetch a hit => sub (h j hj u hu live i fetch a hit)

/-- Split a write prefix at a deterministic intermediate state. -/
theorem writePrefix_append {P : Program} {s u : State} {k j : ℕ} {E : Finset ℕ}
    (path : run P k s = PMF.pure u)
    (first : WritePrefix P s k E) (second : WritePrefix P u j E) :
    WritePrefix P s (k+j) E := by
  intro l hl v hv live i fetch a hit
  by_cases early : l < k
  · exact first l early v hv live i fetch a hit
  · have split : l = k+(l-k) := by omega
    rw [split, run_add, path, PMF.pure_bind] at hv
    exact second (l-k) (by omega) v hv live i fetch a hit

theorem prefixIn_mono {t : Text} {m : Memory} {k : ℕ} {E F : Finset ℕ}
    (h : PrefixIn t m k E) (sub : E ⊆ F) : PrefixIn t m k F :=
  fun P s hm live placed => writePrefix_mono (h P s hm live placed) sub

theorem prefixIn_skip (m : Memory) (E : Finset ℕ) : PrefixIn .skip m 0 E := by
  intro _ _ _ _ _ j hj
  omega

theorem prefixIn_seq {w : Window} {t₁ t₂ : Text} {m u : Memory} {k j : ℕ} {E F : Finset ℕ}
    (path : Steps w t₁ m u k) (first : PrefixIn t₁ m k E) (second : PrefixIn t₂ u j F) :
    PrefixIn (.seq t₁ t₂) m (k+j) (E ∪ F) := by
  intro P s hm live placed
  obtain ⟨v, hv, pc, running, span⟩ := path s hm
  exact writePrefix_append (span P live placed.first _ le_rfl).run
    (writePrefix_mono (first P s hm live placed.first) Finset.subset_union_left)
    (writePrefix_mono (second P v hv (running live) (pc ▸ placed.second)) Finset.subset_union_right)

theorem prefixIn_atom {m : Memory} {E : Finset ℕ} (op : Named.Op (Fin 256))
    (written : (op.lower bank 0).writeAddress m ∈ E) : PrefixIn (.atom op) m 1 E := by
  intro P s hm _ placed j hj u hu _ i fetch a hit
  obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
  have same : u = s := (PMF.mem_support_pure_iff _ _).mp hu
  subst u
  have instr : i = (op.lower bank 0).instruction := by
    have h := placed 0 (by simp [fragment, locations, Named.Stmt.lower])
    rw [Nat.add_zero, fetch] at h
    simpa [fragment, locations, Event.instruction, Named.Stmt.lower] using h
  have target (o : Op) : writeTarget s.mem o.instruction = some (o.writeAddress s.mem) := by
    cases o <;> rfl
  rw [instr, target, hm] at hit
  exact (Option.some.inj hit) ▸ written

theorem prefixIn_block {w : Window} {m : Memory} {E : Finset ℕ} (ops : Ops)
    (safe : safeBlock w ops m) (written : writesIn E ops m) :
    PrefixIn (block ops) m ops.length E := by
  induction ops generalizing m with
  | nil => exact prefixIn_skip m E
  | cons op ops ih =>
      have p₁ := prefixIn_atom op written.1
      have p₂ := ih safe.2.2 written.2
      simpa only [block, List.length_cons, Nat.add_comm 1, Finset.union_self] using
        prefixIn_seq (Steps.atom op safe.1 safe.2.1) p₁ p₂

/-- A bounded returning execution with its value, final frame and actual write prefix. -/
@[expose] def Runs (w : Window) (t : Text) (m : Memory) (ticks : ℕ) (E : Finset ℕ)
    (post : Memory → Prop) : Prop :=
  ∃ u k, Steps w t m u k ∧ k ≤ ticks ∧ post u ∧ SameOutside E m u ∧ PrefixIn t m k E

namespace Runs

theorem skip (w : Window) (m : Memory) (E : Finset ℕ) {post : Memory → Prop} (h : post m) :
    Runs w .skip m 0 E post :=
  ⟨m, 0, Steps.skip w m, le_rfl, h, SameOutside.refl E m, prefixIn_skip m E⟩

theorem mono {w : Window} {t : Text} {m : Memory} {k j : ℕ} {E F : Finset ℕ}
    {post next : Memory → Prop} (h : Runs w t m k E post) (sub : E ⊆ F) (budget : k ≤ j)
    (value : ∀ u, SameOutside E m u → post u → next u) : Runs w t m j F next := by
  obtain ⟨u, l, path, hl, hu, fr, pre⟩ := h
  exact ⟨u, l, path, hl.trans budget, value u fr hu, frame_mono fr sub, prefixIn_mono pre sub⟩

theorem result {w : Window} {t : Text} {m : Memory} {k : ℕ} {E : Finset ℕ}
    {post next : Memory → Prop} (h : Runs w t m k E post)
    (value : ∀ u, SameOutside E m u → post u → next u) : Runs w t m k E next :=
  h.mono (Finset.Subset.refl E) le_rfl value

theorem seq {w : Window} {t₁ t₂ : Text} {m : Memory} {k j : ℕ} {E F : Finset ℕ}
    {post next : Memory → Prop} (first : Runs w t₁ m k E post)
    (second : ∀ u, SameOutside E m u → post u → Runs w t₂ u j F next) :
    Runs w (.seq t₁ t₂) m (k+j) (E ∪ F) next := by
  obtain ⟨u, a, f, ha, hpost, frame, writes⟩ := first
  obtain ⟨v, b, g, hb, hv, frame', writes'⟩ := second u frame hpost
  exact ⟨v, a+b, f.seq g, Nat.add_le_add ha hb, hv, frame_union_trans frame frame',
    prefixIn_seq f writes writes'⟩

theorem seq_same {w : Window} {t₁ t₂ : Text} {m : Memory} {k j : ℕ} {E : Finset ℕ}
    {post next : Memory → Prop} (first : Runs w t₁ m k E post)
    (second : ∀ u, SameOutside E m u → post u → Runs w t₂ u j E next) :
    Runs w (.seq t₁ t₂) m (k+j) E next := by
  simpa only [Finset.union_self] using first.seq second

theorem atom {w : Window} {m : Memory} {E : Finset ℕ} {post : Memory → Prop}
    (op : Named.Op (Fin 256)) (det : ∀ d, op.lower bank 0 ≠ .fairBit d)
    (safe : safeOp w m (op.lower bank 0)) (written : (op.lower bank 0).writeAddress m ∈ E)
    (value : post ((op.lower bank 0).eval m false)) :
    Runs w (.atom op) m 1 E post := by
  refine ⟨_, 1, Steps.atom op det safe, le_rfl, value, ?_, prefixIn_atom op written⟩
  intro a ha
  exact (op.lower bank 0).eval_preserves m false a (fun eq => ha (eq ▸ written))

theorem block {w : Window} {m : Memory} {E : Finset ℕ} {post : Memory → Prop} (ops : Ops)
    (safe : safeBlock w ops m) (written : writesIn E ops m)
    (value : post (evalBlock ops m)) : Runs w (LinftySVP.Layered.block ops) m ops.length E post :=
  ⟨_, ops.length, Steps.block ops safe, le_rfl, value,
    evalBlock_frame written, prefixIn_block ops safe written⟩

end Runs

theorem coinFree_seq {a b : Text} (ha : coinFree (lowered a) = true) (hb : coinFree (lowered b) = true) :
    coinFree (lowered (.seq a b)) = true := by
  change (coinFree (lowered a) && coinFree (lowered b)) = true
  rw [ha, hb]
  rfl

end RSA.RAM.Lib.Compose
