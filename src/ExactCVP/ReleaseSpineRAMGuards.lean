import ExactCVP.ReleaseSpineRAMBudget

/-!
# Charges for conditional transfers

The library's instruction bounds for a conditional jump bound the register
address. We also bound the magnitude tested and the relocated target, even
on a branch that falls through.
-/

namespace CVPRelease.SpineRAM

open LinftySVP.Algorithm (Memory State Program Instr run bits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
variable {j k L : ℕ} {u v : Memory} {W : Window} {entry : State} {P : Program}

open LinftySVP.Algorithm (run_add run_one constState step_const)
open GaussRAM (relocate)
variable {A' B : ℕ} {x y' : Text} {r : Fin 256} {i : Instr} {mid : State}

def jumpOK (A' B : ℕ) (u : Memory) (i : Instr) : Prop :=
  ∀ r target, i = .jmpPos r target → target < 2^A' ∧ bits (u r) ≤ B

def Tests (L A' B : ℕ) (x : Text) (u : Memory) (k : ℕ) : Prop :=
  ∀ (P : Program) (e : State), e.mem = u → e.halted = false →
    At P e.pc (fragment ctl (lowered x) e.pc) → e.pc+(lowered x).size ≤ L →
      AtSteps P k e (jumpOK A' B)

structure Limits (L A' B : ℕ) : Prop where
  big : L < 2^A'
  one : 1 ≤ B

theorem at_join {ok : Memory → Instr → Prop} (go : run P j entry = PMF.pure mid)
    (early : AtSteps P j entry ok) (late : AtSteps P k mid ok) :
    AtSteps P (j+k) entry ok := by
  intro t ht s hs live i fetch
  by_cases h : t < j
  · exact early t h s hs live i fetch
  rw [show t = j+(t-j) by omega, run_add, go, PMF.pure_bind] at hs
  exact late (t-j) (by omega) s hs live i fetch

theorem at_one {ok : Memory → Instr → Prop} (fetch : P[entry.pc]? = some i)
    (fits : ok entry.mem i) : AtSteps P 1 entry ok := by
  intro t ht s hs _ op read
  obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
  obtain rfl : s = entry := (PMF.mem_support_pure_iff _ _).mp hs
  rw [fetch] at read
  rwa [← Option.some.inj read]

theorem Limits.test (h : Limits L A' B) {a t : ℕ}
    (fetch : P[entry.pc]? = some (.jmpPos a t)) (ht : t ≤ L) (wd : bits (entry.mem a) ≤ B) :
    AtSteps P 1 entry (jumpOK A' B) := by
  refine at_one fetch ?_
  rintro r target eq
  cases eq
  exact ⟨ht.trans_lt h.big, wd⟩

theorem Limits.edge (h : Limits L A' B) (live : entry.halted = false)
    (code : At P entry.pc [.const ctl 1, .jmpPos ctl k]) (lim : k ≤ L) :
    AtSteps P 2 entry (jumpOK A' B) := by
  have first : P[entry.pc]? = some (.const ctl 1) := by simpa using code 0 (by simp)
  have next : P[(constState entry ctl 1).pc]? = some (.jmpPos ctl k) := by
    simpa [constState, FasterSVP.RAM.State.advance] using code 1 (by simp)
  refine at_join ((run_one ..).trans (step_const P entry ctl 1 live first))
    (at_one first (fun _ _ eq => by cases eq)) (h.test next lim ?_)
  change bits ((entry.mem.update ctl 1) ctl) ≤ B
  rw [Finsupp.update_apply, ite_eq_left rfl]
  exact h.one

def straight : Instr → Bool
  | .jmpPos .. => false
  | _ => true

theorem Tests.direct (path : Steps W x u v k)
    (ok : VarianceRAM.checked (CenterRAM.image x) = true)
    (direct : (CenterRAM.image x).all straight = true) : Tests L A' B x u k := by
  intro P e he live code _ j hj s hs _ op fetch a t jump
  subst u
  have data := PickScan.local_prefix ok path live code
  obtain ⟨_, lo, hi, _⟩ := data j hj s hs
  let off := s.pc - e.pc
  have lt : off < (CenterRAM.image x).length := by
    rw [CenterRAM.image, LinftySVP.Algorithm.Structured.fragment_length]
    unfold off; omega
  have pc : e.pc + off = s.pc := Nat.add_sub_of_le lo
  rw [CenterRAM.image_at] at code
  have hit := code off (by simpa using lt)
  rw [pc, fetch, List.getElem?_map, List.getElem?_eq_getElem lt] at hit
  have valid := List.all_eq_true.mp direct _ (List.getElem_mem lt)
  have same : straight (relocate e.pc (CenterRAM.image x)[off]) = straight (CenterRAM.image x)[off] :=
    by cases (CenterRAM.image x)[off] <;> rfl
  rw [← same, ← Option.some.inj hit, jump] at valid
  contradiction

theorem Tests.seq (a : Tests L A' B x u j) (path : Steps W x u v j)
    (b : Tests L A' B y' v k) : Tests L A' B (.seq x y') u (j+k) := by
  intro P e he live code lim
  change e.pc + ((lowered x).size + (lowered y').size) ≤ L at lim
  obtain ⟨z, mem, pc, on, go⟩ := path e he
  have second : At P z.pc (fragment ctl (lowered y') z.pc) := pc ▸ code.second
  exact at_join (go P live code.first _ le_rfl).run (a P e he live code.first (by omega))
    (b P z mem (on live) second (by omega))

theorem Tests.yes (h : Limits L A' B) (on : 0 < u r.val) (wd : bits (u r.val) ≤ B)
    (a : Tests L A' B x u k) : Tests L A' B (.ifPos r x y') u (1+k) := by
  intro P e he live code lim
  change e.pc+((lowered x).size+(lowered y').size+3) ≤ L at lim
  obtain ⟨head, _, _, branch⟩ := Returning.if_parts code
  rw [show bank.address 0 r = r.val from Nat.zero_add _] at head
  let s := testState r.val (e.pc+(lowered y').size+3) e
  have pc : s.pc = e.pc+(lowered y').size+3 := by
    simp [s, LinftySVP.Algorithm.Structured.testState_pc, he, on]
  exact at_join (test_run live head) (h.test head (by change e.pc+(lowered y').size+3 ≤ L; omega) (by rwa [he]))
    (a P s he rfl (pc ▸ branch) (by omega))

theorem Tests.no (h : Limits L A' B) (off : ¬0 < u r.val) (wd : bits (u r.val) ≤ B)
    (path : Steps W y' u v k) (b : Tests L A' B y' u k) :
    Tests L A' B (.ifPos r x y') u (1+k+2) := by
  intro P e he live code lim
  change e.pc+((lowered x).size+(lowered y').size+3) ≤ L at lim
  obtain ⟨head, branch, back, _⟩ := Returning.if_parts code
  rw [show bank.address 0 r = r.val from Nat.zero_add _] at head
  let s := testState r.val (e.pc+(lowered y').size+3) e
  have pc : s.pc = e.pc+1 := by
    simp [s, LinftySVP.Algorithm.Structured.testState_pc, he, off]
  have here : At P s.pc (fragment ctl (lowered y') s.pc) := pc ▸ branch
  obtain ⟨z, _, site, on, go⟩ := path s he
  have edge : At P z.pc [.const ctl 1, .jmpPos ctl
      (e.pc+(lowered y').size+3+(lowered x).size)] := by rw [site, pc]; exact back
  rw [Nat.add_assoc]
  exact at_join (test_run live head) (h.test head (by change e.pc+(lowered y').size+3 ≤ L; omega) (by rwa [he]))
    (at_join (go P rfl here _ le_rfl).run (b P s he rfl here (by omega))
      (h.edge (on rfl) edge (by omega)))

theorem Tests.done (h : Limits L A' B) (off : u 219 = 0) : Tests L A' B loop u 3 := by
  intro P e he live code lim
  change e.pc+((lowered body).size+5) ≤ L at lim
  have here : At P e.pc (fragment ctl (.whilePos 219 (lowered body)) e.pc) := code
  obtain ⟨head, exitAt, _, _⟩ := here.whileParts
  let s := testState 219 (e.pc+3) e
  have pc : s.pc = e.pc+1 := by
    simp [s, LinftySVP.Algorithm.Structured.testState_pc, he, off]
  have edge : At P s.pc [.const ctl 1, .jmpPos ctl (e.pc+(lowered body).size+5)] := pc ▸ exitAt
  exact at_join (test_run live head)
    (h.test head (by omega) (by rw [he, off]; exact Nat.zero_le _))
    (h.edge (entry := s) rfl edge lim)

theorem Tests.more (h : Limits L A' B) (on : u 219 = 1) (path : Steps W body u v k)
    (one : Tests L A' B body u k) (rest : Tests L A' B loop (v.update ctl 1) j) :
    Tests L A' B loop u (1+k+2+j) := by
  intro P e he live code lim
  change e.pc+((lowered body).size+5) ≤ L at lim
  have here : At P e.pc (fragment ctl (.whilePos 219 (lowered body)) e.pc) := code
  obtain ⟨head, _, atBody, back⟩ := here.whileParts
  let s := testState 219 (e.pc+3) e
  have pc : s.pc = e.pc+3 := by simp [s, LinftySVP.Algorithm.Structured.testState_pc, he, on]
  have inside : At P s.pc (fragment ctl (lowered body) s.pc) := pc ▸ atBody
  obtain ⟨z, mem, site, awake, go⟩ := path s he
  have edge : At P z.pc [.const ctl 1, .jmpPos ctl e.pc] := by rw [site, pc]; exact back
  let t := transfer ctl e.pc z
  have backPC : t.pc = e.pc := transfer_pc ..
  have backMem : t.mem = v.update ctl 1 := by
    simp [t, LinftySVP.Algorithm.Structured.transfer_mem, mem]
  rw [Nat.add_assoc, Nat.add_assoc]
  exact at_join (test_run live head) (h.test head (by omega) (by rw [he, on]; exact h.one))
    (at_join (go P rfl inside _ le_rfl).run (one P s he rfl inside (by omega))
      (at_join (run_transfer _ _ _ _ (awake rfl) edge) (h.edge (awake rfl) edge (by omega))
        (rest P t backMem rfl (backPC ▸ code) (by rw [backPC]; exact lim))))

#print axioms Tests.more
#print axioms Tests.direct

end CVPRelease.SpineRAM
