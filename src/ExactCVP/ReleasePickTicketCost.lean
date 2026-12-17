import ExactCVP.ReleasePickTicketSearch

/-! # Exact step counts and ordered reads on an arbitrary tape -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.PickTicket

variable {n base src r T t : ℕ} {w : Window} {m u : Memory}
  {A : Fin n → ℕ} {i₀ : Fin n}

/-- Number of attempted words, including the first valid word if there is one. -/
def used (T : ℕ) : {r : ℕ} → Weights.Tape T r → ℕ
  | 0, _ => 0
  | _+1, x =>
    if Weights.Pure.word (x Weights.Pure.first) < T then 1
    else used T (fun i => x i.succ) + 1

/-- Only the prefix consumed before the loop exits. -/
def stream (T : ℕ) : {r : ℕ} → ℕ → Weights.Tape T r → Ticket.Reads
  | 0, _, _ => []
  | _+1, p, x =>
    let y := x Weights.Pure.first
    tagReads p (List.ofFn y) ++
      if Weights.Pure.word y < T then []
      else stream T (p + Nat.clog 2 T) (fun i => x i.succ)

theorem used_le (x : Weights.Tape T r) : used T x ≤ r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    rw [used]
    split
    · omega
    · exact Nat.succ_le_succ (ih _)

theorem used_all (x : Weights.Tape T r) (h : Weights.Pure.firstAccepted T x = none) :
    used T x = r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Weights.Pure.firstAccepted] at h
    rw [used]
    split
    next yes => rw [dite_eq_left yes] at h; cases h
    next no => rw [dite_eq_right no] at h; rw [ih _ h]

theorem stream_addresses (src : ℕ) (x : Weights.Tape T r) :
    (stream T src x).map Prod.fst = List.range' src (used T x * Nat.clog 2 T) := by
  induction r generalizing src with
  | zero => simp [stream, used]
  | succ r ih =>
    simp only [stream, used, List.map_append, tagReads_addresses, List.length_ofFn]
    split
    · simp
    · rw [ih, Nat.succ_mul, Nat.add_comm (_ * Nat.clog 2 T) (Nat.clog 2 T), ← List.range'_append, Nat.one_mul]

/-- Exactly one search on success. The additional two instructions are the difference
between publishing the selected row and advancing after a rejection. -/
def extraTicks (A : Fin n → ℕ) : Option (Fin (Weights.Pure.total A)) → ℕ
  | none => 0
  | some k => 2 + Ticket.ticks (Weights.cumulative A) k.val

def searchReads (base : ℕ) (A : Fin n → ℕ) :
    Option (Fin (Weights.Pure.total A)) → Ticket.Reads
  | none => []
  | some k => Lookup.probes base A k.val

theorem searchReads_bound (base : ℕ) (A : Fin n → ℕ) (k : Option (Fin (Weights.Pure.total A))) :
    (searchReads base A k).length ≤ Nat.log 2 n + 1 ∧
      ((searchReads base A k).map Prod.fst).Nodup := by
  cases k with
  | none => exact ⟨Nat.zero_le _, List.nodup_nil⟩
  | some k => exact ⟨Lookup.probes_length .., Lookup.probes_nodup ..⟩

section Clock

open Weights.Pure (total firstAccepted)

/-- A rejected round including its back edge costs nine instructions per bit plus sixteen.
The three exit instructions are always executed. -/
def loopTicks (A : Fin n → ℕ) (x : Weights.Tape (total A) r) : ℕ :=
  3 + used (total A) x * (9 * Nat.clog 2 (total A) + 16) +
    extraTicks A (firstAccepted (total A) x)

def loopReads (base src : ℕ) (A : Fin n → ℕ) (x : Weights.Tape (total A) r) :=
  stream (total A) src x ++ searchReads base A (firstAccepted (total A) x)

def ticks (A : Fin n → ℕ) (x : Weights.FlatTape (total A) r) : ℕ :=
  15 + 7 * Nat.clog 2 (total A) + loopTicks A (Weights.blocks x)

/-- The total read is separate from the logarithmic probes. In particular the last
cell may also be visited in the search. -/
def reads (base src : ℕ) (A : Fin n → ℕ) (x : Weights.FlatTape (total A) r) : Ticket.Reads :=
  (base+(n-1), (total A : ℤ)) :: loopReads base src A (Weights.blocks x)

def budget (n T r : ℕ) : ℕ :=
  20 + 7 * Nat.clog 2 T + r * (9 * Nat.clog 2 T + 16) + Ticket.budget n

theorem ticks_le (A : Fin n → ℕ) (x : Weights.FlatTape (total A) r) :
    ticks A x ≤ budget n (total A) r := by
  have he (k : Option (Fin (total A))) : extraTicks A k ≤ 2 + Ticket.budget n := by
    cases k with
    | none => exact Nat.zero_le _
    | some k => exact Nat.add_le_add_left (Ticket.ticks_le ..) _
  have := he (firstAccepted (total A) (Weights.blocks x))
  have := Nat.mul_le_mul_right (9 * Nat.clog 2 (total A) + 16)
    (used_le (T := total A) (Weights.blocks x))
  unfold ticks loopTicks budget
  omega

theorem budget_eq (n T r : ℕ) :
    budget n T r = 41 + 7 * Nat.clog 2 T + r * (9 * Nat.clog 2 T + 16) + 13 * Nat.log 2 n := by
  unfold budget Ticket.budget Ticket.fuel
  omega

theorem budget_log (n T r : ℕ) :
    budget n T r ≤ 48 * (r + 1) * (Nat.log 2 T + 1) + 13 * Nat.log 2 n := by
  have h : Nat.clog 2 T ≤ Nat.log 2 T + 1 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr (Ticket.lt_pow_fuel T).le
  rw [budget_eq]
  have := Nat.mul_le_mul_left r h
  simp only [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.mul_left_comm r 9, Nat.mul_assoc] at *
  omega

end Clock

#print axioms used
#print axioms stream
#print axioms stream_addresses
#print axioms ticks_le
#print axioms budget_log

end CVPRelease.PickTicket
