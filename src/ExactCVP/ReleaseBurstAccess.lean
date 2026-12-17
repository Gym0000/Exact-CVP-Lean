import ExactCVP.ReleaseBurstRun

/-! The chronological RAW schedule on real instructions. Exactly one
load is executed per visit, and the stores form one contiguous interval. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Burst

variable {w : Window} {u p m B q k n : ℕ} {right : Bool} {i j : Fin u}
variable {a v : Memory} {row : Array (Fin u)} {xs : List (Fin u)}

open Slots (Access observe)

def loadAddress : Access → Option ℕ
  | .read x => some x
  | _ => none

theorem remaining_loads (p q n : ℕ) :
    (remaining p q n).filterMap loadAddress = List.range' p n := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    simp [remaining, rowTrace, List.filterMap_cons, loadAddress, ih, List.range'_succ]

theorem remaining_stores (p q n : ℕ) :
    (remaining p q n).filterMap Slots.storeAddress = List.range' q (3*n) := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    simp [remaining, rowTrace, List.filterMap_cons, Slots.storeAddress, ih, Nat.mul_succ,
      List.range'_succ]

theorem schedule_loads (p q n : ℕ) :
    (schedule p q n).filterMap loadAddress = List.range' p n := by
  simp [schedule, List.filterMap_cons, loadAddress, remaining_loads]

theorem schedule_stores (p q n : ℕ) :
    (schedule p q n).filterMap Slots.storeAddress = List.range' q (3*n) := by
  simp [schedule, List.filterMap_cons, Slots.storeAddress, remaining_stores]

theorem remaining_load_at (p q : ℕ) (hk : k < n) :
    (remaining p q n)[20*k+2]? = some (.read (p+k)) := by
  induction k generalizing n p q with
  | zero => cases n with
    | zero => omega
    | succ n => rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [show 20*(k+1)+2 = (20*k+2)+20 by omega, show p+(k+1) = p+1+k by omega]
      simp only [remaining, rowTrace, List.cons_append, List.nil_append, List.getElem?_cons_succ]
      exact ih _ _ (by omega)

theorem schedule_load_at (p q : ℕ) (hk : k < n) :
    (schedule p q n)[20*k+7]? = some (.read (p+k)) := by
  simp only [schedule, List.cons_append, List.nil_append, List.getElem?_cons_succ]
  exact remaining_load_at _ _ hk

variable {P : Program} {s : State}

/-- Quantifies over every fetched instruction and every supported state,
including direct reads and the pointer operands of stores. -/
def ReadBound (P : Program) (s : State) (t p n : ℕ) : Prop :=
  AtSteps P t s fun mem op => ∀ x ∈ readCells mem op, 256 < x → p ≤ x ∧ x < p+n

theorem Recorded.sources (h : Recorded P s (schedule p q n)) :
    AtSteps P (ticks n) s (fun mem op =>
      ∀ x ∈ readCells mem op, LocalReg x ∨ p ≤ x ∧ x < p+n) := by
  intro l hl v hv _ op fetch x read
  by_cases reg : LocalReg x
  · exact Or.inl reg
  right
  rw [← schedule_length p q] at hl
  obtain ⟨obs,account⟩ := h.at_clock hl hv fetch
  have seen : Access.read x ∈ schedule p q n :=
    (obs.symm.trans (account x read reg)) ▸ List.getElem_mem hl
  have hit : x ∈ (schedule p q n).filterMap loadAddress :=
    List.mem_filterMap.mpr ⟨_,seen,rfl⟩
  rw [schedule_loads] at hit
  obtain ⟨j,lt,eq⟩ := List.mem_range'.mp hit
  simp only [Nat.one_mul] at eq
  omega

theorem Recorded.readBound (h : Recorded P s (schedule p q n)) : ReadBound P s (ticks n) p n := by
  intro l hl v hv live op fetch x read high
  exact (h.sources l hl v hv live op fetch x read).resolve_left (by unfold LocalReg; omega)

/-- The witness is an actual fetched load at the indicated clock. -/
def LoadsAt (P : Program) (s : State) (t x : ℕ) : Prop :=
  ∃ v d r, run P t s = PMF.pure v ∧ v.halted = false ∧
    P[v.pc]? = some (.load d r) ∧ (v.mem r).toNat = x

theorem Recorded.load (h : Recorded P s (schedule p q n)) (hk : k < n) :
    LoadsAt P s (20*k+7) (p+k) := by
  have lt : 20*k+7 < (schedule p q n).length := by rw [schedule_length, ticks]; omega
  obtain ⟨v,op,path,live,fetch,obs,_⟩ := h _ lt
  have atK := schedule_load_at p q hk
  rw [List.getElem?_eq_getElem lt, ← obs] at atK
  cases op <;> simp [observe] at atK
  exact ⟨v,_,_,path,live,fetch,atK⟩

theorem ReadBound.no_suppressed (h : ReadBound P s (ticks (min B m)) p (min B m))
    (high : 256 < p) (cut : B ≤ k) :
    AtSteps P (ticks (min B m)) s (fun mem op => p+k ∉ readCells mem op) := by
  intro l hl v hv live op fetch read
  have := h l hl v hv live op fetch _ read (by omega)
  omega

theorem ReadBound.empty {t : ℕ} (h : ReadBound P s t p 0) :
    AtSteps P t s (fun mem op => ∀ x ∈ readCells mem op, x ≤ 256) := by
  intro l hl v hv live op fetch x read
  by_contra! high
  have := h l hl v hv live op fetch _ read high
  omega

end CVPRelease.Burst

