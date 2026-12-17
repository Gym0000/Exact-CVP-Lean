import ExactCVP.ReleaseOrientTestPlaced

/-!
# Accesses of the placed fragment

A returning Steps proof works even in a caller with halts before the
fragment and no suffix. Such a run must fetch inside the fragment at every
proper prefix. Transferring these prefixes to the actual caller makes the
direct operands of the compiled text a bound on all dynamic accesses.
-/

namespace CVPRelease.OrientTest

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVP.Parameters (Schedule)

variable {P : Program} {s x z : State} {j k : ℕ}

/-- Every supported state before a live return has a real, nonhalting fetch. -/
theorem fetch_live (path : run P k s = PMF.pure z) (live : z.halted = false)
    (lt : j < k) (hx : x ∈ (run P j s).support) :
    P[x.pc]? ≠ none ∧ P[x.pc]? ≠ some .halt := by
  have running (l : ℕ) (le : l ≤ k) (t : State) (ht : t ∈ (run P l s).support) :
      t.halted = false := by
    by_contra bad
    have h : t.halted = true := Bool.eq_true_of_not_eq_false bad
    have last : t ∈ (run P k s).support := by
      rw [← Nat.add_sub_of_le le, run_add]
      apply (PMF.mem_support_bind_iff _ _ _).mpr
      exact ⟨t, ht, by rw [run_halted P _ t h]; exact (PMF.mem_support_pure_iff _ _).mpr rfl⟩
    rw [path, PMF.mem_support_pure_iff] at last
    exact bad (last.symm ▸ live)
  have active := running j lt.le x hx
  have next (t : State) (stepEq : step P x = PMF.pure t) : t.halted = false := by
    apply running (j+1) lt
    rw [run_add]
    apply (PMF.mem_support_bind_iff _ _ _).mpr
    exact ⟨x, hx, by rw [run_one, stepEq]; exact (PMF.mem_support_pure_iff _ _).mpr rfl⟩
  constructor
  · intro missing
    have stuck : step P x = PMF.pure { x with halted := true } := by
      simp [step, FasterSVP.RAM.step, active, missing]
    exact Bool.noConfusion (next _ stuck)
  · intro stop
    exact Bool.noConfusion (next _ (step_halt P x active stop))

/-- Every executed instruction of a returning fragment is in its own code,
independently of the caller's prefix and continuation. -/
theorem fetch_in_fragment {w : Window} {code : Text} {m y : Memory}
    (path : Steps w code m y k) (hm : s.mem = m) (live : s.halted = false)
    (put : At P s.pc (fragment ctl (lowered code) s.pc)) :
    AtSteps P k s (fun _ op => op ∈ fragment ctl (lowered code) s.pc) := by
  let body := fragment ctl (lowered code) s.pc
  let pad : Program := List.replicate s.pc .halt
  let Q := pad ++ body
  have size : pad.length = s.pc := List.length_replicate
  have localPut : At Q s.pc body := by
    have atBody : At Q (0 + pad.length) body := (At.self Q).right
    rwa [Nat.zero_add, size] at atBody
  obtain ⟨t, _, _, active, all⟩ := path s hm
  have localRun := (all Q live localPut _ le_rfl).run
  have fetch (l : ℕ) (hl : l < k) (u : State) (hu : u ∈ (run Q l s).support) :
      Q[u.pc]? = P[u.pc]? ∧ ∀ op, P[u.pc]? = some op → op ∈ body := by
    obtain ⟨present, ok⟩ := fetch_live localRun (active live) hl hu
    have lo : pad.length ≤ u.pc := by
      by_contra! below
      apply ok
      rw [show Q = pad ++ body from rfl, List.getElem?_append_left below]
      exact List.getElem?_replicate_of_lt (by rwa [← size])
    have hi : u.pc < Q.length := by
      by_contra! outside
      exact present (List.getElem?_eq_none outside)
    have bound : u.pc - s.pc < body.length := by
      rw [show Q = pad ++ body from rfl, List.length_append] at hi
      omega
    have localEq : Q[u.pc]? = body[u.pc - s.pc]? := by
      rw [show Q = pad ++ body from rfl, List.getElem?_append_right lo, size]
    have callerEq : P[u.pc]? = body[u.pc - s.pc]? := by
      have eq := put (u.pc - s.pc) bound
      rwa [Nat.add_sub_of_le (by omega : s.pc ≤ u.pc)] at eq
    exact ⟨localEq.trans callerEq.symm, fun _ eq =>
      List.mem_of_getElem? (callerEq.symm.trans eq)⟩
  have transfer (l : ℕ) (hl : l ≤ k) (u : State) (hu : u ∈ (run P l s).support) :
      u ∈ (run Q l s).support := by
    induction l generalizing u with
    | zero => exact hu
    | succ l ih =>
      rw [run_add] at hu ⊢
      obtain ⟨v, hv, stepV⟩ := (PMF.mem_support_bind_iff _ _ _).mp hu
      have hq := ih (by omega) v hv
      have eq := (fetch l hl v hq).1
      have same : step Q v = step P v := by simp only [step, FasterSVP.RAM.step, eq]
      exact (PMF.mem_support_bind_iff _ _ _).mpr
        ⟨v, hq, by rw [run_one, same, ← run_one]; exact stepV⟩
  intro l hl u hu _ op get
  exact (fetch l hl u (transfer l hl.le u hu)).2 op get

/-- All direct cells touched by the lowered program, including destinations.
In particular neither 201 nor any measured count or pointer is addressed. -/
def addresses : List ℕ := [20, 21, 22, 23, 27, 200, 202, 203, 204, 210, 211, 212, 256]

/-- This check is uniform in the placement and in the memory used to resolve
effective addresses. The text contains no indirect instructions. -/
theorem compiled_addresses (pc : ℕ) (m : Memory) :
    (fragment ctl (lowered program) pc).all
      (fun op => (memoryAddresses m op).all (fun a => decide (a ∈ addresses))) = true := rfl

/-- The actual five scratch registers, three outputs and one control cell. -/
def writeCells : Finset ℕ := rg 20 4 ∪ {27, 210, 211, 212, 256}

variable {m y : Memory} {w : Window} {c : Schedule} {n u v : ℕ}

/-- Every operand address and destination of every active instruction in
the real prefix is in the thirteen-cell bank. -/
theorem accesses (path : Steps w program m y k) (hm : s.mem = m) (live : s.halted = false)
    (put : At P s.pc (fragment ctl (lowered program) s.pc)) :
    AtSteps P k s (fun mem op => ∀ a ∈ memoryAddresses mem op, a ∈ addresses) := by
  intro l hl t ht on op get a ha
  have loc := fetch_in_fragment path hm live put l hl t ht on op get
  have all := List.all_eq_true.mp (compiled_addresses s.pc t.mem) op loc
  exact of_decide_eq_true (List.all_eq_true.mp all a ha)

private theorem target_mem {op : Instr} {a : ℕ} (hit : writeTarget m op = some a) :
    a ∈ memoryAddresses m op := by
  cases op <;> simp [writeTarget] at hit <;> simp [memoryAddresses, hit]

theorem prefix_writeCells (path : Steps w program m y k) (pre : PrefixIn program m k writes) :
    PrefixIn program m k writeCells := by
  intro Q t hm live put l hl x hx on op get a hit
  have old := pre Q t hm live put l hl x hx on op get a hit
  have addr := accesses path hm live put l hl x hx on op get a (target_mem hit)
  simp [writes, BudgetGate.scratch] at old
  simp [addresses] at addr
  simp [writeCells]
  omega

/-- Refine the frame by applying the placement-independent prefix proof to
a placement at zero. The unique end memory works at all other PCs as well. -/
theorem frame_writeCells (path : Steps w program m y k) (pre : PrefixIn program m k writeCells) :
    SameOutside writeCells m y := by
  let start : State := ⟨0, m, false, 0, space m⟩
  let Q := fragment ctl (lowered program) 0
  obtain ⟨t, mem, _, _, placed⟩ := path start rfl
  have runAt := (placed Q rfl (At.self Q) _ le_rfl).run
  have ht : t ∈ (run Q k start).support := by
    rw [runAt]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  rw [← mem]
  exact (pre Q start rfl rfl (At.self Q)).frame k le_rfl t ht

/-- Refined Compose.Runs interface for callers using the remaining scratch
registers, including 24–26 and 28–29, for their own live data. -/
theorem tight_run (room : BudgetGate.Room w n (dataWidth c u v)) (i : AtInput c n u v m) :
    Runs w program m (ticks c n) writeCells (Output c n u v m) := by
  obtain ⟨out, j, path, count, val, _, pre⟩ := program_run room i
  have tight := prefix_writeCells path pre
  exact ⟨out, j, path, count, val, frame_writeCells path tight, tight⟩

/-- The frame and read restrictions apply to the same placed execution,
including all intermediate states in its support. -/
structure Footprint (P : Program) (s z : State) (k : ℕ) : Prop where
  addressesIn : AtSteps P k s (fun mem op => ∀ a ∈ memoryAddresses mem op, a ∈ addresses)
  prefixIn : PrefixIn program s.mem k writeCells
  written : WritePrefix P s k writeCells
  frame : SameOutside writeCells s.mem z.mem

theorem Returned.footprint (ret : Returned c n u v P s z k) (live : s.halted = false)
    (put : At P s.pc (fragment ctl (lowered program) s.pc)) :
    Footprint P s z k := by
  have pre := prefix_writeCells ret.steps ret.prefixIn
  exact ⟨accesses ret.steps rfl live put, pre, pre P s rfl live put, frame_writeCells ret.steps pre⟩

theorem Footprint.excludes (h : Footprint P s z k) {a : ℕ} (away : a ∉ addresses) :
    AtSteps P k s (fun mem op => a ∉ memoryAddresses mem op) :=
  fun l hl t ht on op get ha => away (h.addressesIn l hl t ht on op get a ha)

theorem Footprint.frame_at (h : Footprint P s z k) (le : j ≤ k)
    (hx : x ∈ (run P j s).support) : SameOutside writeCells s.mem x.mem :=
  h.written.frame j le x hx

/-- In particular there is no read of a pair count, schedule h word or
count pointer. All three words are excluded at every active prefix. -/
theorem Footprint.no_extra (h : Footprint P s z k) :
    AtSteps P k s (fun mem op => 201 ∉ memoryAddresses mem op ∧
      205 ∉ memoryAddresses mem op ∧ 206 ∉ memoryAddresses mem op) := by
  intro l hl t ht on op get
  exact ⟨h.excludes (a := 201) (by decide) l hl t ht on op get,
    h.excludes (a := 205) (by decide) l hl t ht on op get,
    h.excludes (a := 206) (by decide) l hl t ht on op get⟩

#print axioms fetch_in_fragment
#print axioms compiled_addresses
#print axioms prefix_writeCells
#print axioms frame_writeCells
#print axioms tight_run
#print axioms Returned.footprint
#print axioms Footprint.frame_at
#print axioms Footprint.no_extra

end CVPRelease.OrientTest
