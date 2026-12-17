import ExactCVP.ReleaseRouteEvent
import ExactCVP.ReleaseTapeRAM

/-! # Exact returning runs with source and destination bounds

The low bank includes the compiler control cell. The additional read set
describes only high data. The read certificate covers all fetched operands,
including effective sources of indirect loads, at every supported prefix.
-/

namespace CVPRelease.RouteTape

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open TapeRAM (Resident Reads readsIn sources Accesses)
open LinftySVP.Algorithm renaming bits → wordBits, Memory → Mem, Program → Prog, State → St

/-- Registers and the high data cells allowed for this particular call. -/
def allowed (R : Finset ℕ) := rg 0 257 ∪ R

theorem mem_allowed {R : Finset ℕ} {a : ℕ} :
    a ∈ allowed R ↔ a < 257 ∨ a ∈ R := by simp [allowed]

structure Checked (W : Window) (t : Text) (m v : Mem) (k : ℕ) (E R : Finset ℕ) : Prop
    extends Edge.ExactRun W t m v k E where
  reads : ∀ (P : Prog) (s : St), s.mem = m → s.halted = false →
    At P s.pc (fragment ctl (lowered t) s.pc) → AtSteps P k s (Reads (allowed R))

namespace Checked

variable {W : Window} {t b : Text} {m v z : Mem} {k j n : ℕ}
  {E F R S : Finset ℕ} {r : Fin 256}

theorem ops (os : Ops) (safe : safeBlock W os m) (wr : writesIn E os m)
    (rd : readsIn (allowed R) os m) :
    Checked W (block os) m (evalBlock os m) os.length E R := by
  refine ⟨Edge.ExactRun.ofBlock os safe wr, ?_⟩
  rintro P s rfl live placed
  exact TapeRAM.block_reads safe rd live placed

theorem mono (x : Checked W t m v k E R) (wr : E ⊆ F) (rd : R ⊆ S) :
    Checked W t m v k F S := by
  refine ⟨x.toExactRun.enlarge wr, ?_⟩
  intro P s hm live placed l hl y hy on i fetch a ha
  exact Finset.union_subset_union (Finset.Subset.refl _) rd
    (x.reads P s hm live placed l hl y hy on i fetch a ha)

theorem seq (x : Checked W t m v k E R) (y : Checked W b v z j E R) :
    Checked W (.seq t b) m z (k+j) E R := by
  refine ⟨x.toExactRun.seq y.toExactRun, ?_⟩
  intro P s hm live placed
  obtain ⟨u, hu, pc, running, span⟩ := x.steps s hm
  exact TapeRAM.atSteps_join (span P live placed.first _ le_rfl).run
    (x.reads P s hm live placed.first) (y.reads P u hu (running live) (pc ▸ placed.second))

theorem done (room : 256 < W.hi) (ctrl : ctl ∈ E) (off : m r.val = 0) :
    Checked W (.whilePos r b) m (m.update ctl 1) 3 E R := by
  have zero : ¬ 0 < m r.val := by omega
  have wide : wordBits (m r.val) ≤ (W.env 0).width := by rw [off]; exact Nat.zero_le _
  refine ⟨⟨Steps.whileDone zero room wide, (SameOutside.refl _ m).update ctrl 1,
    prefixIn_whileDone zero ctrl⟩, ?_⟩
  intro P s hm live placed
  have loop : At P s.pc (fragment ctl (.whilePos r.val (lowered b)) s.pc) := by
    simpa only [Named.Stmt.lower, bank_address_zero] using placed
  obtain ⟨jump, out, _, _⟩ := loop.whileParts
  let x := testState r.val (s.pc+3) s
  have pc : x.pc = s.pc+1 := by simp [x, LinftySVP.Algorithm.Structured.testState_pc, hm, zero]
  have reg : r.val ∈ allowed R := mem_allowed.mpr (.inl (by omega))
  have c : ctl ∈ allowed R := mem_allowed.mpr (.inl (by decide))
  exact TapeRAM.atSteps_join (k := 1) (j := 2) (test_run live jump)
    (Accesses.test (W := E) jump reg).1
    (Accesses.edge (s := x) rfl (pc.symm ▸ out) c ctrl).1

theorem more (room : 256 < W.hi) (ctrl : ctl ∈ E) (count : m r.val = (↑(n+1 : ℕ) : ℤ))
    (bound : n < W.hi) (body : Checked W b m v k E R)
    (tail : Checked W (.whilePos r b) (v.update ctl 1) z j E R) :
    Checked W (.whilePos r b) m z (1+k+2+j) E R := by
  have on : 0 < m r.val := by omega
  have wide : wordBits (m r.val) ≤ (W.env 0).width := by rw [count]; exact address_word bound
  refine ⟨⟨Steps.whileMore on room wide body.steps tail.steps,
    (body.frame.update ctrl 1).trans tail.frame,
    prefixIn_whileMore on ctrl body.steps body.writes tail.writes⟩, ?_⟩
  intro P s hm live placed
  have loop : At P s.pc (fragment ctl (.whilePos r.val (lowered b)) s.pc) := by
    simpa only [Named.Stmt.lower, bank_address_zero] using placed
  obtain ⟨jump, _, atBody, atBack⟩ := loop.whileParts
  let x := testState r.val (s.pc+3) s
  have pc : x.pc = s.pc+3 := by simp [x, LinftySVP.Algorithm.Structured.testState_pc, hm, on]
  have code : At P x.pc (fragment ctl (lowered b) x.pc) := pc.symm ▸ atBody
  obtain ⟨y, mem, ypc, running, span⟩ := body.steps x hm
  have back : At P y.pc [.const ctl 1, .jmpPos ctl s.pc] := by
    rw [ypc, pc]
    exact atBack
  let u := transfer ctl s.pc y
  have um : u.mem = v.update ctl 1 := by rw [LinftySVP.Algorithm.Structured.transfer_mem, mem]
  have up : u.pc = s.pc := transfer_pc ..
  have reg : r.val ∈ allowed R := mem_allowed.mpr (.inl (by omega))
  have c : ctl ∈ allowed R := mem_allowed.mpr (.inl (by decide))
  simpa only [Nat.add_assoc] using
    TapeRAM.atSteps_join (test_run live jump) (Accesses.test (W := E) jump reg).1
      (TapeRAM.atSteps_join (span P rfl code _ le_rfl).run (body.reads P x hm rfl code)
        (TapeRAM.atSteps_join (run_transfer P ctl s.pc y (running rfl) back)
          (Accesses.edge (running rfl) back c ctrl).1
          (tail.reads P u um rfl (up.symm ▸ placed))))

end Checked

#print axioms Checked.more

end CVPRelease.RouteTape
