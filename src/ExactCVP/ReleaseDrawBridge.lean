import ExactCVP.ReleaseDrawRun
import ExactCVP.ReleaseDrawLaw

/-!
Handoff from a writer to the scalar reader in one physical program. The writer
may choose the memory and all state metadata as functions of its random bits.
The continuation sees the full state, including the original bit buffer.
-/

namespace CVPRelease.Draw
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {N src : ℕ} {w : Window} {P : Program} {x : Fin N → Bool}
  {s z : State} {m : Memory} {xs : List Bool}

theorem OutputAt.nat (h : OutputAt m src xs) : (m 20).toNat = Pilot.B.pack xs := by
  rw [h.value, Int.toNat_natCast]

theorem OutputAt.width (h : OutputAt m src xs) : bits (m 20) ≤ xs.length := by
  rw [h.value]
  exact pack_bits _

theorem OutputAt.ticket_val (h : OutputAt m src (List.ofFn x)) :
    (m 20).toNat = (ticket x).val := h.nat

theorem InputAt.ofFn (base : m 200 = (src : ℤ)) (len : m 201 = (N : ℤ))
    (data : Pilot.B.Tagged m src (List.ofFn x)) : InputAt m src (List.ofFn x) :=
  ⟨base, by rw [List.length_ofFn, len], data⟩

/-- The exact meaning of tagged memory in terms of the writer's vector indices. -/
theorem tagged_ofFn_iff :
    Pilot.B.Tagged m src (List.ofFn x) ↔ ∀ i, m (src + i.val) = Pilot.B.tag (x i) := by
  constructor
  · intro h i
    simpa [List.get_eq_getElem] using h ⟨i.val, by simp⟩
  · intro h i
    simpa [List.get_eq_getElem] using h ⟨i.val, by simpa using i.isLt⟩

/-- A uniform upper bound for charged elapsed time, including placement-dependent
jump prices. L can be the caller's entire image length. -/
def charge (w : Window) (L N : ℕ) : ℕ := w.unit L * ticks N

theorem charge_le (w : Window) (L N : ℕ) :
    charge w L N ≤ (1 + 3 * addressBits (max w.hi L) + ((w.env L).width + 1)^2) *
      (9 * (N + 1)) :=
  Nat.mul_le_mul_left _ (ticks_le N)

/-- A live state at the entrance to the reader, at any program counter. -/
structure Entry (P : Program) (src : ℕ) (x : Fin N → Bool) (s : State) : Prop where
  input : InputAt s.mem src (List.ofFn x)
  live : s.halted = false
  placed : At P s.pc (fragment ctl (lowered packText) s.pc)

/-- A return in this very program, with the complete execution certificate. -/
structure Returned (w : Window) (P : Program) (src : ℕ) (x : Fin N → Bool)
    (s z : State) : Prop where
  pc : z.pc = s.pc + 15
  live : z.halted = false
  result : OutputAt z.mem src (List.ofFn x)
  frame : SameOutside writes s.mem z.mem
  stores : WritePrefix P s (ticks N) writes
  span : Span w P.length P s z (ticks N)

theorem Returned.time (h : Returned w P src x s z) :
    z.time ≤ s.time + charge w P.length N := h.span.time

theorem Returned.prefix_frame (h : Returned w P src x s z) {k : ℕ}
    (hk : k ≤ ticks N) {u : State} (hu : u ∈ (run P k s).support) :
    SameOutside writes s.mem u.mem :=
  h.stores.frame k hk u hu

theorem Returned.continue_run (h : Returned w P src x s z) (extra : ℕ) :
    run P (ticks N + extra) s = run P extra z := by
  rw [run_add, h.span.run, PMF.pure_bind]

/-- Placement itself supplies the limit for all jump targets. -/
theorem Entry.returns (h : Entry P src x s) (b : Bounds w src N) :
    ∃ z, Returned w P src x s z := by
  have limit : s.pc + 15 ≤ P.length := by
    have last : 14 < (fragment ctl (lowered packText) s.pc).length := by
      rw [fragment_length, packText_size]
      decide
    have atLast := h.placed 14 last
    rw [List.getElem?_eq_getElem last] at atLast
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp atLast
    omega
  have bound : Bounds w src (List.ofFn x).length := by rwa [List.length_ofFn]
  obtain ⟨z, pc, live, out, fr, pre, span, _⟩ := pack_placed bound h.input h.live h.placed limit
  rw [List.length_ofFn] at pre span
  exact ⟨z, pc, live, out, fr, pre, span⟩

/-- The joint state law after a fair-bit writer and the reader. Each uniform
ticket indexes the *actual* return on the corresponding bits. No hypothesis
about the continuation is needed, even if it reads the buffer again, modifies
caller registers, branches on the ticket, or draws more coins. -/
theorem pack_after_writer {before : ℕ} {writer : (Fin N → Bool) → State}
    (b : Bounds w src N) (law : run P before s = (fairBits N).map writer)
    (ready : ∀ x, Entry P src x (writer x)) :
    ∃ ret : Fin (2 ^ N) → State,
      (∀ x, Returned w P src x (writer x) (ret (ticket x))) ∧
      (∀ t, ((ret t).mem 20).toNat = t.val) ∧
      run P (before + ticks N) s = (uniform (Fin (2 ^ N))).map ret ∧
      ∀ extra, run P (before + ticks N + extra) s =
        (uniform (Fin (2 ^ N))).bind (fun t => run P extra (ret t)) := by
  choose finish hf using fun x => (ready x).returns b
  let ret := finish ∘ (ticketEquiv N).symm
  have back (x : Fin N → Bool) : ret (ticket x) = finish x := by
    change finish ((ticketEquiv N).symm (ticketEquiv N x)) = _
    rw [Equiv.symm_apply_apply]
  have returned (x : Fin N → Bool) : Returned w P src x (writer x) (ret (ticket x)) :=
    (back x).symm ▸ hf x
  have run_eq : run P (before + ticks N) s = (uniform (Fin (2 ^ N))).map ret := by
    rw [run_add, law, PMF.bind_map, ← fairBits_ticket, PMF.map_comp]
    change (fairBits N).bind (fun x => run P (ticks N) (writer x)) =
      (fairBits N).bind (fun x => PMF.pure (ret (ticket x)))
    exact congrArg (PMF.bind (fairBits N)) (funext fun x => (returned x).span.run)
  refine ⟨ret, returned, ?_, run_eq, fun extra => ?_⟩
  · intro t
    obtain ⟨x, rfl⟩ := (ticket_bijective N).surjective t
    exact (returned x).result.ticket_val
  · rw [run_add P (before + ticks N), run_eq, PMF.bind_map]
    rfl

/-- The bit-time estimate also bounds growth of the real sparse peak counter
when the caller's initial peak accounts for its memory. -/
theorem Returned.peak (h : Returned w P src x s z) (hw : WellFormed s) :
    z.peak ≤ s.peak + 2 * charge w P.length N := by
  have hz : z ∈ (run P (ticks N) s).support := by rw [h.span.run]; simp
  have := peak_le_initial_plus_twice_elapsed P (ticks N) s z hw hz
  have := h.time
  omega

/-- The only observation used to state a writer's marginal law. The runtime
implementation of the read is exactly `packText`. -/
def observe (src N : ℕ) (s : State) (i : Fin N) : Bool :=
  decide (s.mem (src + i.val) = 2)

theorem Entry.observe_eq (h : Entry P src x s) : observe src N s = x := by
  funext i
  rw [observe, tagged_ofFn_iff.mp h.input.data i]
  cases x i <;> decide

private theorem bind_agree {α β : Type*} {p : PMF α} {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  apply PMF.ext
  intro b
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr ha, zero_mul, zero_mul]

/-- A writer may also have unrelated randomness. Only the marginal law of
its tagged cells is needed for uniformity of the physical output register. -/
theorem pack_marginal {before : ℕ} (b : Bounds w src N)
    (fair : (run P before s).map (observe src N) = fairBits N)
    (ready : ∀ u ∈ (run P before s).support, ∃ x : Fin N → Bool, Entry P src x u) :
    (run P (before + ticks N) s).map (fun z => (z.mem 20).toNat) =
      (uniform (Fin (2 ^ N))).map Fin.val := by
  rw [run_add, PMF.map_bind, ← fairBits_ticket, ← fair, PMF.map_comp, PMF.map_comp]
  apply bind_agree
  intro u hu
  obtain ⟨x, hx⟩ := ready u hu
  obtain ⟨z, hz⟩ := hx.returns b
  rw [hz.span.run, PMF.pure_map]
  simp only [Function.comp_apply, hx.observe_eq, hz.result.ticket_val]

end CVPRelease.Draw
