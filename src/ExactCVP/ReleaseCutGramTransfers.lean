import ExactCVP.ReleaseCutGramPlaced

/-!
# Widths of actual indirect transfers

The machine's instruction bounds for an indirect operation constrain its
pointer. To account for sparse space we also track the word transferred.
The witnesses below are observations of the caller at each tick.
-/

namespace CVPRelease.CutGram

open LinftySVP.Algorithm (Memory State Program run bits)
open LinftySVP.Algorithm.Structured (At fragment testState testState_pc transfer transfer_pc
  transfer_mem run_transfer)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Chunks (Access Follows indirect blockLog)
open Edge (Log Observed ExactRun)
open GramRAM

def FitsAccess (d : ℕ) : Option Access → Prop
  | none => True
  | some (.read _ z) | some (.write _ z) => bits z ≤ d

/-- Every load and store in an exact-length interval transfers a small word. -/
def Transfers (d : ℕ) (t : Text) (x : Memory) (k : ℕ) : Prop :=
  ∃ l : Log, l.length = k ∧ Observed t x l ∧ ∀ a ∈ l, FitsAccess d a

namespace Transfers

variable {W : Window} {x y : Memory} {k j d : ℕ} {E : Finset ℕ}
  {r : Fin 256} {t b : Text}

theorem at_tick {P : Program} {s v : State} (h : Transfers d t s.mem k)
    (live : s.halted = false) (here : At P s.pc (code t s.pc))
    (hj : j < k) (hv : v ∈ (run P j s).support) : FitsAccess d (indirect v.mem P[v.pc]?) := by
  obtain ⟨l, rfl, obs, fit⟩ := h
  rw [obs P s rfl live here j hj v hv]
  exact fit _ (List.getElem_mem hj)

theorem seq (first : Transfers d t x k) (path : ExactRun W t x y k E)
    (next : Transfers d b y j) : Transfers d (.seq t b) x (k+j) := by
  obtain ⟨l, len, obs, wl⟩ := first
  obtain ⟨z, hz, rest, wz⟩ := next
  exact ⟨l ++ z, by rw [List.length_append, len, hz], obs.seq path len rest,
    List.forall_mem_append.mpr ⟨wl, wz⟩⟩

theorem direct (ops : Ops)
    (det : ∀ op ∈ ops, ∀ a, op.lower bank 0 ≠ .fairBit a)
    (no : blockLog ops x = List.replicate k none) : Transfers d (block ops) x k := by
  refine ⟨_, List.length_replicate, Observed.ops ops det no, ?_⟩
  intro a ha
  obtain rfl := (List.mem_replicate.mp ha).2
  trivial

theorem done (off : ¬0 < x r.val) : Transfers d (.whilePos r b) x 3 := by
  refine ⟨[none, none, none], rfl, ?_, by simp [FitsAccess]⟩
  rintro P s rfl live placed
  have atLoop : At P s.pc (fragment ctl (.whilePos r.val (lowered b)) s.pc) := by
    simpa only [LinftySVP.Algorithm.Structured.Named.Stmt.lower, bank_address_zero] using placed
  obtain ⟨test, exitAt, _, _⟩ := atLoop.whileParts
  let v := testState r.val (s.pc+3) s
  have pc : v.pc = s.pc+1 := by simp [v, testState_pc, off]
  have exitCode : At P v.pc [.const ctl 1, .jmpPos ctl (s.pc+(lowered b).size+5)] :=
    pc.symm ▸ exitAt
  exact (Follows.jump test).append (test_run live test) (Follows.transfer (s := v) rfl exitCode)

theorem more (on : 0 < x r.val) (path : ExactRun W b x y k E)
    (one : Transfers d b x k) (tail : Transfers d (.whilePos r b) (y.update ctl 1) j) :
    Transfers d (.whilePos r b) x (1+k+2+j) := by
  obtain ⟨l, len, obs, wl⟩ := one
  obtain ⟨z, hz, rest, wz⟩ := tail
  refine ⟨[none] ++ (l ++ ([none, none] ++ z)), ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, len, hz]
    omega
  · rintro P s rfl live placed
    have atLoop : At P s.pc (fragment ctl (.whilePos r.val (lowered b)) s.pc) := by
      simpa only [LinftySVP.Algorithm.Structured.Named.Stmt.lower, bank_address_zero] using placed
    obtain ⟨test, _, branch, edge⟩ := atLoop.whileParts
    let v := testState r.val (s.pc+3) s
    have pc : v.pc = s.pc+3 := by simp [v, testState_pc, on]
    have atBody : At P v.pc (code b v.pc) := pc.symm ▸ branch
    obtain ⟨u, mem, ret, running, spans⟩ := path.steps v rfl
    have back : At P u.pc [.const ctl 1, .jmpPos ctl s.pc] := by rw [ret, pc]; exact edge
    let a := transfer ctl s.pc u
    have same : a.pc = s.pc := transfer_pc ..
    have next := rest P a (by rw [show a = transfer ctl s.pc u from rfl, transfer_mem, mem])
      rfl (same.symm ▸ placed)
    have last := (Follows.transfer (running rfl) back).append
      (run_transfer P ctl s.pc u (running rfl) back) next
    have law : run P l.length v = PMF.pure u := by rw [len]; exact (spans P rfl atBody _ le_rfl).run
    exact (Follows.jump test).append (test_run live test) ((obs P v rfl rfl atBody).append law last)
  · rw [List.forall_mem_append, List.forall_mem_append, List.forall_mem_append]
    exact ⟨by simp [FitsAccess], wl, by simp [FitsAccess], wz⟩

theorem countdown {n : ℕ} {I : ℕ → Memory → Prop}
    (counter : ∀ j s, I j s → s r.val = (j : ℤ))
    (stable : ∀ j s, I j s → I j (s.update ctl 1))
    (step : ∀ j s, j < n → I (j+1) s → ∃ z, ExactRun W b s z k E ∧ I j z)
    (small : ∀ j s, j < n → I (j+1) s → Transfers d b s k) (start : I n x) :
    Transfers d (.whilePos r b) x (n*(k+3)+3) := by
  suffices loop : ∀ a ≤ n, ∀ u, I a u → Transfers d (.whilePos r b) u (a*(k+3)+3) from
    loop n le_rfl x start
  intro a
  induction a with
  | zero =>
    intro _ u inv
    rw [Nat.zero_mul, Nat.zero_add]
    exact done (by rw [counter _ _ inv]; simp)
  | succ a ih =>
    intro ha u inv
    obtain ⟨y, path, next⟩ := step a u ha inv
    rw [show (a+1)*(k+3)+3 = 1+k+2+(a*(k+3)+3) by rw [Nat.succ_mul]; omega]
    exact more (by rw [counter _ _ inv]; omega) path (small a u ha inv)
      (ih (by omega) _ (stable _ _ next))

end Transfers

#print axioms Transfers.at_tick
#print axioms Transfers.more
#print axioms Transfers.countdown
end CVPRelease.CutGram
