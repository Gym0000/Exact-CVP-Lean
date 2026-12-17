module

public import RSA.RAM.Lib.Frame

/-! Execution, frame and prefix writes for the same placed path. -/

public section

namespace RSA.RAM.Lib.Scalar

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit

structure Trace (w : Window) (E : Finset ℕ) (t : Text) (m u : Memory) (k : ℕ) : Prop where
  steps : Steps w t m u k
  prefixIn : PrefixIn t m k E

namespace Trace

theorem frame {w E t m u k} (h : Trace w E t m u k) : SameOutside E m u := by
  let s : State := ⟨0, m, false, 0, 0⟩
  let P := fragment ctl (lowered t) 0
  have placed : At P s.pc (fragment ctl (lowered t) s.pc) := At.self _
  obtain ⟨z, hz, _, _, span⟩ := h.steps s rfl
  have ret := (span P rfl placed _ le_rfl).run
  have writes := h.prefixIn P s rfl rfl placed
  have kept := writes.frame k le_rfl z (by rw [ret]; simp)
  simpa only [show s.mem = m from rfl, hz] using kept

theorem mono {w E F t m u k} (h : Trace w E t m u k) (sub : E ⊆ F) : Trace w F t m u k := by
  refine ⟨h.steps, ?_⟩
  intro P s hs live placed j hj z hz running i fetch a ha
  exact sub (h.prefixIn P s hs live placed j hj z hz running i fetch a ha)

theorem seq {w E a b m u v k j} (f : Trace w E a m u k) (g : Trace w E b u v j) :
    Trace w E (.seq a b) m v (k+j) := by
  refine ⟨f.steps.seq g.steps, ?_⟩
  intro P s hs live placed l hl z hz running i fetch addr hit
  by_cases early : l < k
  · exact f.prefixIn P s hs live placed.first l early z hz running i fetch addr hit
  · obtain ⟨v, mem, pc, ok, span⟩ := f.steps s hs
    have ret := (span P live placed.first _ le_rfl).run
    rw [← show k+(l-k) = l by omega, run_add, ret, PMF.pure_bind] at hz
    exact g.prefixIn P v mem (ok live) (pc ▸ placed.second) (l-k) (by omega) z hz running i fetch addr hit

private theorem atom {w E m} (op : Named.Op (Fin 256))
    (det : ∀ r, op.lower bank 0 ≠ .fairBit r)
    (safe : safeOp w m (op.lower bank 0)) (write : (op.lower bank 0).writeAddress m ∈ E) :
    Trace w E (.atom op) m ((op.lower bank 0).eval m false) 1 := by
  refine ⟨Steps.atom op det safe, ?_⟩
  intro P s hs _ placed j hj v hv _ i fetch a hit
  obtain rfl : j = 0 := by omega
  have eq : v = s := (PMF.mem_support_pure_iff _ _).mp hv
  subst v
  have first : P[s.pc]? = some (op.lower bank 0).instruction := by
    simpa [fragment, locations, Event.instruction, Named.Stmt.lower] using
      placed 0 (by simp [fragment, locations, Named.Stmt.lower])
  obtain rfl := Option.some.inj (fetch.symm.trans first)
  rw [hs] at hit
  have eq : (op.lower bank 0).writeAddress m = a := by
    generalize op.lower bank 0 = o at hit ⊢
    cases o <;> simpa [Op.instruction, Op.writeAddress, writeTarget] using hit
  exact eq ▸ write

theorem block {w E m} (ops : Ops) (safe : safeBlock w ops m) (writes : writesIn E ops m) :
    Trace w E (LinftySVP.Layered.block ops) m (evalBlock ops m) ops.length := by
  induction ops generalizing m with
  | nil =>
    refine ⟨Steps.skip w m, ?_⟩
    intro _ _ _ _ _ j hj
    exact (Nat.not_lt_zero j hj).elim
  | cons op tail ih =>
    simpa only [LinftySVP.Layered.block, evalBlock, List.length_cons, Nat.add_comm 1] using
      (atom op safe.1 safe.2.1 writes.1).seq (ih safe.2.2 writes.2)

end Trace

/-- Every instruction fetched on a returning path belongs to the placed
fragment. Take a caller padded with halts to localize the path. -/
private theorem local_fetch {w t m u k} (p : Steps w t m u k) (s : State) (hs : s.mem = m)
    (P : Program) (live : s.halted = false) (placed : At P s.pc (fragment ctl (lowered t) s.pc))
    {j : ℕ} (hj : j < k) {v : State} (hv : v ∈ (run P j s).support)
    {i : Instr} (fetch : P[v.pc]? = some i) :
    i ∈ fragment ctl (lowered t) s.pc := by
  let code := fragment ctl (lowered t) s.pc
  let Q := List.replicate s.pc (.halt : Instr) ++ code
  have atQ : At Q s.pc code := by
    intro l hl
    simp [Q, List.getElem?_append_right
      (show (List.replicate s.pc (.halt : Instr)).length ≤ s.pc+l by simp)]
  obtain ⟨z, _, _, running, span⟩ := p s hs
  have fin := (span Q live atQ _ le_rfl).run
  have inside {l : ℕ} (hl : l < k) {x : State} (hx : x ∈ (run Q l s).support) :
      s.pc ≤ x.pc ∧ x.pc < s.pc+code.length := by
    by_contra bad
    have outside : Q[x.pc]? = some .halt ∨ Q[x.pc]? = none := by
      by_cases low : x.pc < s.pc
      · left
        simp [Q, List.getElem?_append_left (l₂ := code)
          (by simpa using low : x.pc < (List.replicate s.pc (.halt : Instr)).length), low]
      · right
        apply List.getElem?_eq_none
        simp [Q]
        omega
    obtain ⟨y, hy⟩ := (step Q x).support_nonempty
    have dead : y.halted = true := by
      by_cases h : x.halted = true
      · rw [step_halted _ _ h] at hy
        exact (PMF.mem_support_pure_iff _ _).mp hy ▸ h
      · have on := Bool.eq_false_iff.mpr h
        rcases outside with halt | missing
        · rw [step_halt _ _ on halt] at hy
          obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
          rfl
        · simp only [FasterSVP.RAM.step, on, Bool.false_eq_true, ite_false, missing] at hy
          obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
          rfl
    have mid : y ∈ (run Q (l+1) s).support := by
      rw [run_add]
      exact (PMF.mem_support_bind_iff ..).mpr ⟨x, hx, by simpa only [run_one] using hy⟩
    have tail : y ∈ (run Q (k-(l+1)) y).support := by rw [run_halted _ _ _ dead]; simp
    have mem : y ∈ (run Q k s).support := by
      rw [← show l+1+(k-(l+1)) = k by omega, run_add]
      exact (PMF.mem_support_bind_iff ..).mpr ⟨y, mid, tail⟩
    rw [fin] at mem
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp mem
    have := running live
    simp_all
  have agrees {l : ℕ} (hl : l < k) {x : State} (hx : x ∈ (run Q l s).support) :
      P[x.pc]? = Q[x.pc]? := by
    obtain ⟨lo, hi⟩ := inside hl hx
    have e : s.pc+(x.pc-s.pc) = x.pc := by omega
    have bound : x.pc-s.pc < code.length := by omega
    rw [← e]
    exact (placed (x.pc-s.pc) bound).trans (atQ (x.pc-s.pc) bound).symm
  have shadow (l : ℕ) (hl : l ≤ k) {x : State} (hx : x ∈ (run P l s).support) :
      x ∈ (run Q l s).support := by
    induction l generalizing x with
    | zero => exact hx
    | succ l ih =>
      rw [run_add] at hx ⊢
      obtain ⟨v, hv, hx⟩ := (PMF.mem_support_bind_iff ..).mp hx
      have qv := ih (by omega) hv
      refine (PMF.mem_support_bind_iff ..).mpr ⟨v, qv, ?_⟩
      have same : step P v = step Q v := by simp only [FasterSVP.RAM.step, agrees (by omega) qv]
      simpa only [run_one, same] using hx
  obtain ⟨lo, hi⟩ := inside hj (shadow j hj.le hv)
  have index := placed (v.pc-s.pc) (by change _ < code.length; omega)
  rw [show s.pc+(v.pc-s.pc) = v.pc by omega, fetch] at index
  exact List.mem_of_getElem? index.symm

@[expose] def directOK : Instr → Bool
  | .const d _ | .add d _ _ | .sub d _ _ | .mul d _ _ | .ediv d _ _
  | .emod d _ _ | .load d _ => decide (d = 256 ∨ (20 ≤ d ∧ d < 200))
  | .jmpPos _ _ => true
  | _ => false

/-- A static check for code whose destinations are all temporary registers. -/
@[expose] def directTemps : Stmt → Bool
  | .skip => true
  | .atom op => directOK op.instruction
  | .seq a b | .ifPos _ a b => directTemps a && directTemps b
  | .whilePos _ a => directTemps a

private theorem direct_mem {c : Stmt} (good : directTemps c = true) (entry : ℕ)
    {i : Instr} (hi : i ∈ fragment ctl c entry) : directOK i = true := by
  have ctrl : directOK (.const ctl 1) = true := rfl
  induction c generalizing entry i with
  | skip => simp [fragment, locations] at hi
  | atom op =>
    obtain rfl : i = op.instruction := by simpa [fragment, locations, Event.instruction] using hi
    exact good
  | seq a b ia ib =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp good
    rcases (by simpa only [fragment_seq, List.mem_append] using hi :
      i ∈ fragment ctl a entry ∨ i ∈ fragment ctl b (entry+a.size)) with h | h
    · exact ia ha _ h
    · exact ib hb _ h
  | ifPos r a b ia ib =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp good
    simp only [fragment_ifPos, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with ((rfl | h) | (rfl | rfl)) | h
    · rfl
    · exact ib hb _ h
    · exact ctrl
    · rfl
    · exact ia ha _ h
  | whilePos r a ia =>
    simp only [fragment_whilePos, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with ((rfl | rfl | rfl) | h) | (rfl | rfl)
    · rfl
    · exact ctrl
    · rfl
    · exact ia good _ h
    · exact ctrl
    · rfl

theorem Trace.ofDirect {w t m u k} (p : Steps w t m u k) (good : directTemps (lowered t) = true) :
    Trace w temps t m u k := by
  refine ⟨p, ?_⟩
  intro P s hs live placed j hj z hz _ i fetch a hit
  have legal := direct_mem good _ (local_fetch p s hs P live placed hj hz fetch)
  cases i <;> simp_all [directOK, writeTarget, temps]

end RSA.RAM.Lib.Scalar
