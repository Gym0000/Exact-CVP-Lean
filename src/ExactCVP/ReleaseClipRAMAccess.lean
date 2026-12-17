import ExactCVP.ReleaseClipRAMCost

/-! # Exact indirect stores at actual instruction ticks -/

namespace CVPRelease.ClipRAM

open LinftySVP.Algorithm (bits addressBits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun)

open Chunks (blockLog indirect)
open Edge (Observed Log loopLog)
open ScoreRAM (Traced)

variable {W : Window} {s y : Memory} {p q r m n u w : ℕ} {e : ℤ}
  {A : Spec.Basis m n} {X : IntTable m n} {z : Spec.Coeff n}
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.Structured (At fragment SameOutside)

variable {P : Program} {x b : State} {H L : ℕ}
open ScoreRAM (stores stores_append)

def zeroStores (d l : ℕ) := List.ofFn fun i : Fin l => (d+i.rev.val, (0 : ℤ))

theorem zero_stores (d l : ℕ) : stores (zeroLog d l) = zeroStores d l := by
  rw [zeroLog, stores_append,
    ScoreRAM.loop_stores (fun i : Fin l => (d+i.val, (0 : ℤ))) (fun _ => rfl)]
  rfl

theorem clip_stores (p q r u : ℕ) (X : IntTable m n) (z : Spec.Coeff n) (keep : Bool) :
    stores (clipLog p q r u X z keep) =
      zeroStores q m ++ (if keep then [] else zeroStores r n) := by
  have pow : stores (powerLog u) = [] := by
    rw [powerLog, stores_append, ScoreRAM.no_loop_stores (fun _ => rfl)]
    rfl
  have score : stores (ScoreRAM.scoreLog p q r X 0 z) = [] := by
    rw [ScoreRAM.scoreLog, stores_append, ScoreRAM.core_no_stores]
    rfl
  rw [clipLog, setupLog, applyLog, stores_append, stores_append, zero_stores,
    stores_append, pow, stores_append, score, stores_append]
  change (zeroStores q m ++ []) ++ stores (branchLog r n keep) = _
  rw [List.append_nil]
  cases keep
  · exact congrArg (zeroStores q m ++ ·) (zero_stores r n)
  · rfl

theorem zero_length (d l : ℕ) : (zeroLog d l).length = zeroTicks l := by
  rw [zeroLog, List.length_append, Edge.loopLog_length (ticks := 3) (fun _ => rfl)]
  rfl

theorem setup_length (q m u : ℕ) : (setupLog q m u).length = setupTicks m u := by
  rw [setupLog, List.length_append, List.length_append, zero_length, powerLog,
    List.length_append, Edge.loopLog_length (ticks := 2) (fun _ => rfl)]
  rfl

theorem score_length (p q r : ℕ) (X : IntTable m n) (z : Spec.Coeff n) :
    (ScoreRAM.scoreLog p q r X 0 z).length = ScoreRAM.scoreTicks m n := by
  rw [ScoreRAM.scoreLog, List.length_append, ScoreRAM.coreLog_length]
  rfl

/-- Count four initializers, then a loop test and two arithmetic
instructions before the store. Offsets are visited in descending order. -/
def storeTick {l : ℕ} (i : Fin l) := 4 + (i.rev.val * 6 + 1 + 2)

def rejectTick (m u : ℕ) (i : Fin n) :=
  setupTicks m u + (ScoreRAM.scoreTicks m n + (1 + (1 + storeTick i)))

theorem zero_slot (d : ℕ) (i : Fin n) :
    (zeroLog d n)[storeTick i]? = some (some (.write (d+i.val) 0)) := by
  rw [zeroLog, storeTick, List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left]
  have tick := ScoreRAM.loop_tick (f := storeLog d) (c := 3) (a := 2) (fun _ => rfl)
    (by decide) n le_rfl i.rev
  have eq : i.rev.rev.castLE (le_refl n) = i := Fin.rev_rev i
  rw [eq] at tick
  exact tick

theorem target_slot (p q r u : ℕ) (X : IntTable m n) (z : Spec.Coeff n)
    (keep : Bool) (i : Fin m) :
    (clipLog p q r u X z keep)[storeTick i]? = some (some (.write (q+i.val) 0)) := by
  have lt : storeTick i < (zeroLog q m).length := by
    rw [zero_length, zeroTicks, storeTick]
    have := i.rev.isLt
    omega
  rw [clipLog, setupLog, List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_left lt, zero_slot]

theorem reject_slot (p q r u : ℕ) (X : IntTable m n) (z : Spec.Coeff n) (i : Fin n) :
    (clipLog p q r u X z false)[rejectTick m u i]? = some (some (.write (r+i.val) 0)) := by
  rw [clipLog, rejectTick, List.getElem?_append_right (by rw [setup_length]; omega),
    setup_length, Nat.add_sub_cancel_left, applyLog,
    List.getElem?_append_right (by rw [score_length]; omega), score_length, Nat.add_sub_cancel_left]
  change (none :: none :: zeroLog r n)[1+(1+storeTick i)]? = _
  rw [show 1+(1+storeTick i) = storeTick i + 1 + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_cons_succ, zero_slot]

theorem observed_store {log : Log} {a k : ℕ} (trace : Chunks.Follows P x log)
    (slot : log[k]? = some (some (.write a 0))) :
    ∀ c ∈ (run P k x).support, indirect c.mem P[c.pc]? = some (.write a 0) := by
  obtain ⟨lt, value⟩ := List.getElem?_eq_some_iff.mp slot
  exact fun c hc => (trace k lt c hc).trans value

/-- Fetches in the caller, including stores even when the previous
value already happened to be zero. Acceptance has no coefficient stores. -/
theorem clip_store_at (lay : Layout W p q r m n) (h : Input p q r u e X z x.mem)
    (scaled : Scaled A X e) (hx : FitsTable w X) (hz : Fits w z) (he : bits e ≤ w)
    (wide : width w m n u ≤ (W.env 0).width)
    (live : x.halted = false) (here : At P x.pc (clipProgram x.pc)) :
    ∃ log, Chunks.Follows P x log ∧ log.length = ticks m n u (Moves.inside A u z) ∧
      stores log = zeroStores q m ++ (if Moves.inside A u z then [] else zeroStores r n) ∧
      (∀ i : Fin m, ∀ c ∈ (run P (storeTick i) x).support,
        indirect c.mem P[c.pc]? = some (.write (q+i.val) 0)) ∧
      (Moves.inside A u z = false → ∀ i : Fin n, ∀ c ∈ (run P (rejectTick m u i) x).support,
        indirect c.mem P[c.pc]? = some (.write (r+i.val) 0)) := by
  obtain ⟨_, path, _⟩ := clip_exact lay h scaled hx hz he wide
  have tr := path.accesses P x rfl live here
  refine ⟨_, tr, path.length, clip_stores .., fun i => observed_store tr (target_slot ..), ?_⟩
  intro reject i
  rw [reject] at tr
  exact observed_store tr (reject_slot ..)

#print axioms clip_stores
#print axioms clip_store_at
#print axioms zero_stores
#print axioms setup_length
#print axioms zero_slot
#print axioms zero_length
#print axioms score_length
#print axioms observed_store
#print axioms target_slot
#print axioms reject_slot

end CVPRelease.ClipRAM
