import ExactCVP.ReleaseSpineRiseCode

/-! # Traces carrying dynamic access bounds and the actual jump operands -/

namespace CVPRelease.SpineRise

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open PickScan (Fraction power)
open Spine (Frame plan)
open SpineRAM (top record actual Stored)

open LinftySVP.Algorithm (run_one constState step_const)
open SpineRAM (at_join at_one)
variable {lo hi j k L : ℕ} {u v w : Memory} {W : Window} {E F : Finset ℕ}
  {x y : Text} {r : Fin 256} {P : Program} {e : State}

/-- Check high accesses and the signed source of every indirect load.
Indirect stores are excluded altogether. -/
def Inside (lo hi : ℕ) (u : Memory) (i : Instr) : Prop :=
  (∀ q ∈ memoryAddresses u i, 256 < q → lo ≤ q ∧ q < hi) ∧
  (∀ a r, i = .load a r → (lo : ℤ) ≤ u r ∧ u r < (hi : ℤ)) ∧
  (∀ a r, i ≠ .store a r)

def Watch (lo hi L b : ℕ) (u : Memory) (i : Instr) : Prop :=
  Inside lo hi u i ∧ ∀ a t, i = .jmpPos a t → t ≤ L ∧ bits (u a) ≤ b

structure Path (W : Window) (lo hi : ℕ) (E : Finset ℕ) (x : Text)
    (u v : Memory) (k : ℕ) : Prop extends Trace W E x u v k where
  watch : ∀ P e, e.mem = u → e.halted = false →
    At P e.pc (fragment ctl (lowered x) e.pc) → ∀ L, e.pc+(lowered x).size ≤ L →
      AtSteps P k e (Watch lo hi L (W.env 0).width)

namespace Path

theorem mono (h : Path W lo hi E x u v k) (sub : E ⊆ F) : Path W lo hi F x u v k :=
  ⟨h.toTrace.mono sub, h.watch⟩

theorem widen {a b : ℕ} (h : Path W lo hi E x u v k) (left : a ≤ lo) (right : hi ≤ b) :
    Path W a b E x u v k := by
  refine ⟨h.toTrace, ?_⟩
  intro P e he live code L lim i lt s hs on op get
  obtain ⟨hit, jump⟩ := h.watch P e he live code L lim i lt s hs on op get
  refine ⟨⟨fun q mq hq => ?_, ?_, hit.2.2⟩, jump⟩
  · obtain ⟨l,r⟩ := hit.1 q mq hq
    exact ⟨left.trans l, r.trans_le right⟩
  · intro dst src load
    have := hit.2.1 dst src load
    omega

theorem seq (a : Path W lo hi E x u v j) (b : Path W lo hi E y v w k) :
    Path W lo hi E (.seq x y) u w (j+k) := by
  refine ⟨a.toTrace.seq b.toTrace, ?_⟩
  intro P e he live code L lim
  change e.pc + ((lowered x).size + (lowered y).size) ≤ L at lim
  obtain ⟨z, mem, pc, on, go⟩ := a.steps e he
  have second : At P z.pc (fragment ctl (lowered y) z.pc) := pc ▸ code.second
  exact at_join (go P live code.first _ le_rfl).run (a.watch P e he live code.first L (by omega))
    (b.watch P z mem (on live) second L (by omega))

theorem skip (W : Window) (lo hi : ℕ) (E : Finset ℕ) (u : Memory) :
    Path W lo hi E .skip u u 0 :=
  ⟨Trace.skip .., fun _ _ _ _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim⟩

/-- A direct, low-register instruction needs no data-dependent access proof. -/
def low : Instr → Bool
  | .jmpPos .. | .load .. | .store .. => false
  | i => (memoryAddresses 0 i).all (· ≤ 256)

theorem direct (tr : Trace W E x u v k)
    (ok : VarianceRAM.checked (CenterRAM.image x) = true)
    (small : (CenterRAM.image x).all low = true) : Path W lo hi E x u v k := by
  refine ⟨tr, ?_⟩
  intro P e he live code L _ j hj s hs _ op get
  subst u
  obtain ⟨_, first, last, _⟩ := PickScan.local_prefix ok tr.steps live code j hj s hs
  let off := s.pc - e.pc
  have lt : off < (CenterRAM.image x).length := by
    rw [CenterRAM.image, LinftySVP.Algorithm.Structured.fragment_length]
    unfold off; omega
  have pc : e.pc + off = s.pc := Nat.add_sub_of_le first
  rw [CenterRAM.image_at] at code
  have hit := code off (by simpa using lt)
  rw [pc, get, List.getElem?_map, List.getElem?_eq_getElem lt] at hit
  have valid := List.all_eq_true.mp small _ (List.getElem_mem lt)
  have same : low (GaussRAM.relocate e.pc (CenterRAM.image x)[off]) =
      low (CenterRAM.image x)[off] := by cases (CenterRAM.image x)[off] <;> rfl
  rw [← same, ← Option.some.inj hit] at valid
  have lows : (memoryAddresses s.mem op).all (· ≤ 256) = true := by
    cases op <;> first | exact valid | cases valid
  refine ⟨⟨fun q hq h => ?_, ?_, ?_⟩, ?_⟩
  · exact (Nat.not_le.mpr h (of_decide_eq_true (List.all_eq_true.mp lows q hq))).elim
  all_goals rintro a t rfl; cases valid

theorem atom (op : Named.Op (Fin 256)) (tr : Trace W E (.atom op) u v 1)
    (ok : Inside lo hi u (op.lower bank 0).instruction) :
    Path W lo hi E (.atom op) u v 1 := by
  refine ⟨tr, ?_⟩
  intro P e he _ site _ _
  have get : P[e.pc]? = some (op.lower bank 0).instruction := by
    simpa [LinftySVP.Algorithm.Structured.fragment, LinftySVP.Algorithm.Structured.locations,
      LinftySVP.Algorithm.Structured.Event.instruction, Named.Stmt.lower] using
      site 0 (by simp [LinftySVP.Algorithm.Structured.fragment,
        LinftySVP.Algorithm.Structured.locations, Named.Stmt.lower])
  refine at_one get ⟨he.symm ▸ ok, ?_⟩
  intro a t eq
  cases op <;> cases eq

theorem test {a t b : ℕ} (reg : a ≤ 256)
    (get : P[e.pc]? = some (.jmpPos a t)) (lim : t ≤ L) (wd : bits (e.mem a) ≤ b) :
    AtSteps P 1 e (Watch lo hi L b) := by
  refine at_one get ⟨?_, ?_⟩
  · simp [Inside, memoryAddresses]; omega
  · rintro r dest eq; cases eq; exact ⟨lim,wd⟩

theorem edge (live : e.halted = false) (code : At P e.pc [.const ctl 1, .jmpPos ctl k])
    (lim : k ≤ L) : AtSteps P 2 e (Watch lo hi L (W.env 0).width) := by
  have first : P[e.pc]? = some (.const ctl 1) := by simpa using code 0 (by simp)
  have next : P[(constState e ctl 1).pc]? = some (.jmpPos ctl k) := by
    simpa [constState, FasterSVP.RAM.State.advance] using code 1 (by simp)
  refine at_join ((run_one ..).trans (step_const P e ctl 1 live first))
    (at_one first ⟨?_, fun _ _ eq => by cases eq⟩) (test (by decide) next lim ?_)
  · change bits ((e.mem.update ctl 1) ctl) ≤ _
    rw [Finsupp.update_apply, ite_eq_left rfl]
    exact WarmTargets.one_width W
  · simp [Inside, memoryAddresses, show ctl = 256 from rfl]

theorem yes (h : Path W lo hi E x u v k) (on : 0 < u r.val)
    (reg : 256 < W.hi) (wd : bits (u r.val) ≤ (W.env 0).width) :
    Path W lo hi E (.ifPos r x y) u v (1+k) := by
  refine ⟨h.toTrace.ifPos on reg wd, ?_⟩
  intro P e he live code L lim
  change e.pc+((lowered x).size+(lowered y).size+3) ≤ L at lim
  obtain ⟨head, _, _, branch⟩ := Returning.if_parts code
  rw [show bank.address 0 r = r.val from Nat.zero_add _] at head
  let s := testState r.val (e.pc+(lowered y).size+3) e
  have pc : s.pc = e.pc+(lowered y).size+3 := by
    simp [s, LinftySVP.Algorithm.Structured.testState_pc, he, on]
  exact at_join (test_run live head)
    (test r.isLt.le head (by change e.pc+(lowered y).size+3 ≤ L; omega) (by rwa [he]))
    (h.watch P s he rfl (pc ▸ branch) L (by omega))

theorem no (h : Path W lo hi E y u v k) (off : ¬0 < u r.val)
    (reg : 256 < W.hi) (wd : bits (u r.val) ≤ (W.env 0).width) (ctrl : ctl ∈ E) :
    Path W lo hi E (.ifPos r x y) u (v.update ctl 1) (1+k+2) := by
  refine ⟨h.toTrace.ifNonpos off reg wd ctrl, ?_⟩
  intro P e he live code L lim
  change e.pc+((lowered x).size+(lowered y).size+3) ≤ L at lim
  obtain ⟨head, branch, back, _⟩ := Returning.if_parts code
  rw [show bank.address 0 r = r.val from Nat.zero_add _] at head
  let s := testState r.val (e.pc+(lowered y).size+3) e
  have pc : s.pc = e.pc+1 := by
    simp [s, LinftySVP.Algorithm.Structured.testState_pc, he, off]
  have here : At P s.pc (fragment ctl (lowered y) s.pc) := pc ▸ branch
  obtain ⟨z, _, site, on, go⟩ := h.steps s he
  have exitAt : At P z.pc [.const ctl 1, .jmpPos ctl
      (e.pc+(lowered y).size+3+(lowered x).size)] := by rw [site, pc]; exact back
  rw [Nat.add_assoc]
  exact at_join (test_run live head)
    (test r.isLt.le head (by change e.pc+(lowered y).size+3 ≤ L; omega) (by rwa [he]))
    (at_join (go P rfl here _ le_rfl).run (h.watch P s he rfl here L (by omega))
      (edge (on rfl) exitAt (by omega)))


theorem done (reg : 256 < W.hi) (ctrl : ctl ∈ E) (off : ¬0 < u r.val)
    (wd : bits (u r.val) ≤ (W.env 0).width) :
    Path W lo hi E (.whilePos r x) u (u.update ctl 1) 3 := by
  refine ⟨⟨Steps.whileDone off reg wd, (SameOutside.refl E u).update ctrl 1,
    prefixIn_whileDone off ctrl⟩, ?_⟩
  intro P e he live code L lim
  change e.pc+((lowered x).size+5) ≤ L at lim
  change At P e.pc (fragment ctl (.whilePos (0 + r.val) (lowered x)) e.pc) at code
  have here := code
  rw [Nat.zero_add] at here
  obtain ⟨head, leave, _, _⟩ := here.whileParts
  let s := testState r.val (e.pc+3) e
  have pc : s.pc = e.pc+1 := by simp [s, LinftySVP.Algorithm.Structured.testState_pc, he, off]
  have exitAt : At P s.pc [.const ctl 1, .jmpPos ctl (e.pc+(lowered x).size+5)] := pc ▸ leave
  exact at_join (test_run live head) (test r.isLt.le head (by omega) (by rwa [he]))
    (edge (e := s) rfl exitAt lim)

theorem more (reg : 256 < W.hi) (ctrl : ctl ∈ E) (on : 0 < u r.val)
    (wd : bits (u r.val) ≤ (W.env 0).width)
    (h : Path W lo hi E x u v j) (tail : Path W lo hi E (.whilePos r x) (v.update ctl 1) w k) :
    Path W lo hi E (.whilePos r x) u w (1+j+2+k) := by
  refine ⟨⟨Steps.whileMore on reg wd h.steps tail.steps,
    (h.frame.update ctrl 1).trans tail.frame, prefixIn_whileMore on ctrl h.steps h.writes tail.writes⟩, ?_⟩
  intro P e he live code L lim
  change e.pc+((lowered x).size+5) ≤ L at lim
  change At P e.pc (fragment ctl (.whilePos (0 + r.val) (lowered x)) e.pc) at code
  have here := code
  rw [Nat.zero_add] at here
  obtain ⟨head, _, atBody, back⟩ := here.whileParts
  let s := testState r.val (e.pc+3) e
  have pc : s.pc = e.pc+3 := by simp [s, LinftySVP.Algorithm.Structured.testState_pc, he, on]
  have inside : At P s.pc (fragment ctl (lowered x) s.pc) := pc ▸ atBody
  obtain ⟨z, mem, site, awake, go⟩ := h.steps s he
  have jump : At P z.pc [.const ctl 1, .jmpPos ctl e.pc] := by rw [site, pc]; exact back
  let t := transfer ctl e.pc z
  have backPC : t.pc = e.pc := transfer_pc ..
  have backMem : t.mem = v.update ctl 1 := by
    simp [t, LinftySVP.Algorithm.Structured.transfer_mem, mem]
  rw [Nat.add_assoc, Nat.add_assoc]
  exact at_join (test_run live head) (test r.isLt.le head (by omega) (by rwa [he]))
    (at_join (go P rfl inside _ le_rfl).run (h.watch P s he rfl inside L (by omega))
      (at_join (run_transfer _ _ _ _ (awake rfl) jump) (edge (awake rfl) jump (by omega))
        (tail.watch P t backMem rfl (backPC ▸ code) L (by rw [backPC]; exact lim))))

theorem blockPath (ops : Ops) (safe : safeBlock W ops u) (wr : writesIn E ops u)
    (ok : VarianceRAM.checked (CenterRAM.image (block ops)) = true)
    (small : (CenterRAM.image (block ops)).all low = true) :
    Path W lo hi E (block ops) u (evalBlock ops u) ops.length :=
  direct ⟨Steps.block ops safe, evalBlock_frame wr, prefixIn_block ops safe wr⟩ ok small

end Path

#print axioms Path.direct
#print axioms Path.more
#print axioms Path.no

end CVPRelease.SpineRise
