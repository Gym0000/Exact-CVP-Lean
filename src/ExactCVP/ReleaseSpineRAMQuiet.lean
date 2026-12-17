import ExactCVP.ReleaseSpineRAMCode

/-! # Excluding both successor registers from an entire terminal iteration -/

namespace CVPRelease.SpineRAM

open LinftySVP.Algorithm (Memory State Program Instr run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
variable {j k : ℕ} {u v : Memory} {W : Window} {entry : State} {P : Program}

open LinftySVP.Algorithm (run_add run_one constState step_const)
open NextNorm (Untouched)
variable {x y' : Text} {r : Fin 256} {i : Instr} {mid : State} {q : ℕ}

/-- Unlike a frame condition this excludes reads, including indirect ones. -/
def Quiet (x : Text) (u : Memory) (k : ℕ) : Prop :=
  ∀ (P : Program) (e : State), e.mem = u → e.halted = false →
    At P e.pc (fragment ctl (lowered x) e.pc) →
      ∀ q, q = 56 ∨ q = 57 → Untouched P e k q

theorem join_untouched (go : run P j entry = PMF.pure mid)
    (early : Untouched P entry j q) (late : Untouched P mid k q) :
    Untouched P entry (j+k) q := by
  intro t ht s hs live i fetch
  by_cases h : t < j
  · exact early t h s hs live i fetch
  rw [show t = j+(t-j) by omega, run_add, go, PMF.pure_bind] at hs
  exact late (t-j) (by omega) s hs live i fetch

theorem one_untouched (fetch : P[entry.pc]? = some i)
    (miss : q ∉ memoryAddresses entry.mem i) : Untouched P entry 1 q := by
  intro t ht s hs _ op read
  obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
  obtain rfl : s = entry := (PMF.mem_support_pure_iff _ _).mp hs
  rw [fetch] at read
  rwa [← Option.some.inj read]

theorem edge_untouched (live : entry.halted = false)
    (code : At P entry.pc [.const ctl 1, .jmpPos ctl k]) (ne : q ≠ ctl) :
    Untouched P entry 2 q := by
  have first : P[entry.pc]? = some (.const ctl 1) := by simpa using code 0 (by simp)
  have next : P[(constState entry ctl 1).pc]? = some (.jmpPos ctl k) := by
    simpa [constState, FasterSVP.RAM.State.advance] using code 1 (by simp)
  exact join_untouched ((run_one ..).trans (step_const P entry ctl 1 live first))
    (one_untouched first (by simp [memoryAddresses, ne]))
    (one_untouched next (by simp [memoryAddresses, ne]))

namespace Quiet

theorem skip (u : Memory) : Quiet .skip u 0 :=
  fun _ _ _ _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim

theorem atom (op : Named.Op (Fin 256))
    (miss : ∀ q, q = 56 ∨ q = 57 → q ∉ memoryAddresses u (op.lower bank 0).instruction) :
    Quiet (.atom op) u 1 := by
  intro P e he _ code q hq
  have fetch : P[e.pc]? = some (op.lower bank 0).instruction := by
    simpa [LinftySVP.Algorithm.Structured.fragment, LinftySVP.Algorithm.Structured.locations,
      LinftySVP.Algorithm.Structured.Event.instruction, Named.Stmt.lower] using
      code 0 (by simp [LinftySVP.Algorithm.Structured.fragment,
        LinftySVP.Algorithm.Structured.locations, Named.Stmt.lower])
  exact one_untouched fetch (he.symm ▸ miss q hq)

theorem seq (a : Quiet x u j) (path : Steps W x u v j) (b : Quiet y' v k) :
    Quiet (.seq x y') u (j+k) := by
  intro P e he live code q hq
  obtain ⟨z, mem, pc, on, go⟩ := path e he
  have second : At P z.pc (fragment ctl (lowered y') z.pc) := pc ▸ code.second
  exact join_untouched (go P live code.first _ le_rfl).run (a P e he live code.first q hq)
    (b P z mem (on live) second q hq)

theorem ifPos (on : 0 < u r.val) (safe : r.val ≠ 56 ∧ r.val ≠ 57)
    (a : Quiet x u k) : Quiet (.ifPos r x y') u (1+k) := by
  intro P e he live code q hq
  obtain ⟨head, _, _, branch⟩ := Returning.if_parts code
  rw [show bank.address 0 r = r.val from Nat.zero_add _] at head
  let s := testState r.val (e.pc+(lowered y').size+3) e
  have pc : s.pc = e.pc+(lowered y').size+3 := by simp [s, LinftySVP.Algorithm.Structured.testState_pc, he, on]
  exact join_untouched (test_run live head)
    (one_untouched head (by simp only [memoryAddresses, List.mem_singleton]; omega))
    (a P s he rfl (pc ▸ branch) q hq)

theorem ifNonpos (off : ¬0 < u r.val) (safe : r.val ≠ 56 ∧ r.val ≠ 57)
    (path : Steps W y' u v k) (b : Quiet y' u k) :
    Quiet (.ifPos r x y') u (1+k+2) := by
  intro P e he live code q hq
  obtain ⟨head, branch, back, _⟩ := Returning.if_parts code
  rw [show bank.address 0 r = r.val from Nat.zero_add _] at head
  let s := testState r.val (e.pc+(lowered y').size+3) e
  have pc : s.pc = e.pc+1 := by simp [s, LinftySVP.Algorithm.Structured.testState_pc, he, off]
  have here : At P s.pc (fragment ctl (lowered y') s.pc) := pc ▸ branch
  obtain ⟨z, _, site, on, go⟩ := path s he
  have edge : At P z.pc [.const ctl 1, .jmpPos ctl
      (e.pc+(lowered y').size+3+(lowered x).size)] := by rw [site, pc]; exact back
  rw [Nat.add_assoc]
  exact join_untouched (test_run live head)
    (one_untouched head (by simp only [memoryAddresses, List.mem_singleton]; omega))
    (join_untouched (go P rfl here _ le_rfl).run (b P s he rfl here q hq)
      (edge_untouched (on rfl) edge (by change q ≠ 256; omega)))

theorem done (off : u 219 = 0) : Quiet loop u 3 := by
  intro P e he live code q hq
  have here : At P e.pc (fragment ctl (.whilePos 219 (lowered body)) e.pc) := code
  obtain ⟨head, exitAt, _, _⟩ := here.whileParts
  let s := testState 219 (e.pc+3) e
  have pc : s.pc = e.pc+1 := by simp [s, LinftySVP.Algorithm.Structured.testState_pc, he, off]
  have edge : At P s.pc [.const ctl 1, .jmpPos ctl (e.pc+(lowered body).size+5)] :=
    pc ▸ exitAt
  exact join_untouched (test_run live head)
    (one_untouched head (by simp only [memoryAddresses, List.mem_singleton]; omega))
    (edge_untouched (entry := s) rfl edge (by change q ≠ 256; omega))

theorem last (on : u 219 = 1) (path : Steps W body u v k)
    (safe : Quiet body u k) (off : v 219 = 0) : Quiet loop u (1+k+2+3) := by
  intro P e he live code q hq
  have here : At P e.pc (fragment ctl (.whilePos 219 (lowered body)) e.pc) := code
  obtain ⟨head, _, atBody, back⟩ := here.whileParts
  let s := testState 219 (e.pc+3) e
  have pc : s.pc = e.pc+3 := by simp [s, LinftySVP.Algorithm.Structured.testState_pc, he, on]
  have inside : At P s.pc (fragment ctl (lowered body) s.pc) := pc ▸ atBody
  obtain ⟨z, mem, site, awake, go⟩ := path s he
  have edge : At P z.pc [.const ctl 1, .jmpPos ctl e.pc] := by rw [site, pc]; exact back
  let t := transfer ctl e.pc z
  have backPC : t.pc = e.pc := transfer_pc ..
  have stop : t.mem 219 = 0 := by
    simp [t, LinftySVP.Algorithm.Structured.transfer_mem, mem, Finsupp.update_apply, show ctl = 256 from rfl, off]
  rw [Nat.add_assoc, Nat.add_assoc]
  exact join_untouched (test_run live head)
    (one_untouched head (by simp only [memoryAddresses, List.mem_singleton]; omega))
    (join_untouched (go P rfl inside _ le_rfl).run (safe P s he rfl inside q hq)
      (join_untouched (run_transfer _ _ _ _ (awake rfl) edge)
        (edge_untouched (awake rfl) edge (by change q ≠ 256; omega))
        (done stop P t rfl rfl (backPC ▸ code) q hq)))

end Quiet

#print axioms Quiet.last

end CVPRelease.SpineRAM
