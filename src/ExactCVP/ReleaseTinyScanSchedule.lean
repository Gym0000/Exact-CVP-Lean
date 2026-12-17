import ExactCVP.ReleaseTinyScanCost

/-! # Exact times and addresses of the three store passes -/

namespace CVPRelease.TinyScan

open LinftySVP.Algorithm (Memory bits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table Vec digits solve)
open Tiny (leafCount)
open ScoreRAM (Traced)
open Edge (RowAt TableAt ExactRun Observed Log)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)

variable {W : Window} {p : Ports} {n w a j L : ℕ} {C : Table n} {b : Vec n}
  {P : Program} {s z : State}

open Chunks (indirect)
variable {d u r y : State}

/-- The digit write goes to the reusable vector. BackRAM then clears the
current row and writes its final coordinates in descending order. -/
def offsetTick (n a i : ℕ) := digitTick n a + DigitRAM.storeTick i
def clearTick (n a i : ℕ) := backTick n a + BackRAM.clearTick i
def valueTick (n a i : ℕ) := backTick n a + BackRAM.updateTick n i

theorem back_end (ha : a < leafCount n) :
    backTick n a + BackRAM.backTicks n n < ticks n := by
  have := Nat.mul_le_mul_right (period n) ha
  rw [Nat.succ_mul] at this
  unfold backTick digitTick testTick ticks
  unfold period bodyTicks at *
  omega

theorem Here.later {k pc : ℕ} {t : Text} (h : Here P s k pc t u)
    (j : ℕ) {v : State} (hv : v ∈ (run P (k+j) s).support) :
    v ∈ (run P j u).support := by
  rwa [LinftySVP.Algorithm.run_add, h.path, PMF.pure_bind] at hv

def StoreAt (P : Program) (s : State) (n k x : ℕ) (v : ℤ) : Prop :=
  k < ticks n ∧ ∀ u ∈ (run P k s).support, indirect u.mem P[u.pc]? = some (.write x v)

theorem Calls.stores_at (c : Calls p w C b a P s d u r y) (l : Separate p n)
    (f : Fits w C b) (ha : a < leafCount n) (i : Fin n) :
    StoreAt P s n (offsetTick n a i.val) (p.free+i.val) (digits n a i) ∧
    StoreAt P s n (clearTick n a i.val) (cursor p n a+i.rev.val) 0 ∧
    StoreAt P s n (valueTick n a i.val) (cursor p n a+i.rev.val) (candidate C b a i.rev) := by
  obtain ⟨z, go⟩ := DigitRAM.placed ((concrete l w).digit ha (wide_enough ..)) c.digitArgs
    c.digitEntry.live
  have digit := (go P c.digitEntry.code _ le_rfl).store_at i
  have bw : BackRAM.width n (payload n w) 1 ≤ ((machineWindow p n w).env 0).width :=
    (Nat.le_add_left ..).trans (wide_enough ..)
  obtain ⟨clear, put⟩ := BackRAM.stores_at ((concrete l w).back ha) le_rfl c.solveArgs (f.small a)
    bw c.solveEntry.live c.solveEntry.code
  have last := back_end ha
  refine ⟨⟨?_, fun v hv => digit v (c.digitEntry.later _ hv)⟩,
    ⟨?_, fun v hv => (clear i).2 v (c.solveEntry.later _ hv)⟩,
    ⟨?_, fun v hv => (put i).2 v (c.solveEntry.later _ hv)⟩⟩
  · have := DigitRAM.storeTick_lt i
    unfold offsetTick
    unfold backTick at last
    omega
  · exact (Nat.add_lt_add_left (clear i).1 _).trans last
  · exact (Nat.add_lt_add_left (put i).1 _).trans last

/-- Every ordinal uses the first returned bound and each physical candidate
store carries the corresponding mathematical leaf coordinate. -/
theorem stores_at {m : ℕ} {A : Spec.Basis m n} {t : Fin m → ℚ}
    (l : Separate p n) (h : Input p C b s.mem) (f : Fits w C b)
    (target : Backsolve.Target C b A t) (live : s.halted = false)
    (code : At P s.pc (program s.pc)) :
    ∃ start : State, run P (digitTick n 0 + DigitRAM.ticks n) s = PMF.pure start ∧
      (start.mem 220).toNat = leafCount n ∧
      ∀ a < (start.mem 220).toNat, ∀ i : Fin n,
        StoreAt P s n (offsetTick n a i.val) (p.free+i.val) (digits n a i) ∧
        StoreAt P s n (clearTick n a i.val) (cursor p n a+i.rev.val) 0 ∧
        StoreAt P s n (valueTick n a i.val) (cursor p n a+i.rev.val)
          (MixedRadix.decode A t (Tiny.table A) a i.rev) := by
  obtain ⟨_, start, _, _, c, lim, _⟩ := first (concrete l w) h f (wide_enough ..) live code
  refine ⟨start, c.digitEnd.path, lim, ?_⟩
  rw [lim]
  intro a ha i
  obtain ⟨_, _, _, _, call⟩ := calls_at (concrete l w) h f (wide_enough ..) live code ha
  rw [← Backsolve.leaf target ha]
  exact call.stores_at l f ha i

#print axioms Calls.stores_at
#print axioms stores_at

end CVPRelease.TinyScan
