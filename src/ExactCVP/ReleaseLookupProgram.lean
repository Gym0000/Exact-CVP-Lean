import ExactCVP.ReleaseLookupTable

/-!
# Fixed descriptor operations

The builder exits with its countdown register 20 equal to zero. Copy in
ascending order to consume the old destination and count before overwriting
them. A later call refreshes only the ticket, starting from arbitrary scratch.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Lookup

/-- Three copies using the exhausted prefix counter. -/
def shuffle : Ops :=
  [.add r[200] r[201] r[20], .add r[201] r[202] r[20], .add r[202] r[203] r[20]]

/-- The only field that changes for a new ticket is 202. -/
def refresh : Ops := [.const r[20] 0, .add r[202] r[203] r[20]]

def firstSearch : Text := .seq (block shuffle) Ticket.search

/-- Build the table once, rearrange the descriptor and search. -/
def lookupText : Text := .seq Prefix.prefixText firstSearch

/-- Call again with the next ticket in 203 and the table still resident. -/
def reuseText : Text := .seq (block refresh) Ticket.search

theorem clean : coinFree (lowered lookupText) = true := rfl
theorem reuse_clean : coinFree (lowered reuseText) = true := rfl

theorem text_sizes : (lowered lookupText).size = 40 ∧ (lowered reuseText).size = 23 :=
  ⟨rfl, rfl⟩

def searchWrites : Finset ℕ := Ticket.writes ∪ rg 200 3
def reuseWrites : Finset ℕ := insert 202 Ticket.writes
def writes (q N : ℕ) : Finset ℕ := Prefix.writes q N ∪ searchWrites

@[simp] theorem mem_searchWrites {a : ℕ} :
    a ∈ searchWrites ↔ (20 ≤ a ∧ a < 28) ∨ a = 256 ∨ (200 ≤ a ∧ a < 203) := by
  simp only [searchWrites, Finset.mem_union, Ticket.mem_writes, mem_rg]
  omega

@[simp] theorem mem_reuseWrites {a : ℕ} :
    a ∈ reuseWrites ↔ a = 202 ∨ a = 256 ∨ 20 ≤ a ∧ a < 28 := by
  simp [reuseWrites]

@[simp] theorem mem_writes {a q N : ℕ} :
    a ∈ writes q N ↔ (20 ≤ a ∧ a < 28) ∨ a = 256 ∨ (200 ≤ a ∧ a < 203) ∨
      (q ≤ a ∧ a < q+N) := by
  simp only [writes, Finset.mem_union, Prefix.mem_writes, mem_searchWrites]
  omega

theorem writes_eq (q N : ℕ) : writes q N = Prefix.writes q N ∪ rg 200 3 := by
  ext a
  simp only [mem_writes, Finset.mem_union, Prefix.mem_writes, mem_rg]
  omega

theorem reuse_subset : reuseWrites ⊆ searchWrites := by
  intro a ha
  rw [mem_reuseWrites] at ha
  rw [mem_searchWrites]
  omega

/-- Step budgets count both register operations and all control transfers. -/
def budget (N : ℕ) := Prefix.prefixCost N + (3 + Ticket.budget N)
def reuseBudget (N : ℕ) := 2 + Ticket.budget N

theorem costs (N : ℕ) :
    budget N = 10*N + 31 + 13 * Nat.log 2 N ∧
    reuseBudget N = 23 + 13 * Nat.log 2 N := by
  unfold budget reuseBudget Prefix.prefixCost Ticket.budget Ticket.fuel
  omega

variable {N b p q t : ℕ} {A : Fin N → ℕ} {w : Window} {m u : Memory}
  {E F : Finset ℕ} {code : Text} {k : ℕ} {xs : Ticket.Reads}

/-- Weakening a write set leaves the individual physical observations unchanged. -/
theorem widenPath (f : Ticket.Path w E code m u k xs) (sub : E ⊆ F) :
    Ticket.Path w F code m u k xs := by
  refine ⟨f.steps, ?_⟩
  intro P s hm live placed
  have trace := f.trace P s hm live placed
  clear f hm live placed
  induction trace with
  | done => exact .done _
  | tick ok fetch step write _ ih =>
    exact .tick ok fetch step (fun a hit => sub (write a hit)) ih

theorem Table.frame (r : Table w p q b A m) (f : SameOutside searchWrites m u) :
    Table w p q b A u := by
  have hp := r.layout.src
  have hq := r.layout.dst
  apply r.preserve <;> intro i <;> apply f <;> rw [mem_searchWrites] <;> omega

/-- The register rearrangement is a real, load-free three-instruction trace. -/
theorem shuffle_path (h : Prefix.Layout w p q N) (d : Prefix.Descriptor m p q N)
    (zero : m 20 = 0) (reg : m 203 = (t : ℤ)) (paid : bits (t : ℤ) ≤ w.width) :
    ∃ u, Ticket.Path w searchWrites (block shuffle) m u 3 [] ∧
      u 200 = (q : ℤ) ∧ u 201 = (N : ℤ) ∧ u 202 = (t : ℤ) := by
  have room : 256 < w.hi := h.room
  have endOK := h.writeEnd
  have base : addressBits q ≤ (w.env 0).width := address_word (by omega)
  have len : addressBits N ≤ (w.env 0).width := address_word h.count
  have ticket : addressBits t ≤ (w.env 0).width := data_word paid
  have safe : safeBlock w shuffle m := by
    simp [shuffle, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, d.dst, d.count, zero, reg,
      base, len, ticket, show bits (0 : ℤ) = 0 from rfl]
    omega
  have written : writesIn searchWrites shuffle m := by
    simp [shuffle, writesIn, Named.Op.lower, Op.writeAddress]
  refine ⟨_, Ticket.Path.block shuffle safe written, ?_⟩
  simp [shuffle, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, d.dst,
    d.count, zero, reg]

/-- Refreshing the ticket discards the previous answer without reading it.
The zero is initialized locally. -/
theorem refresh_path (room : 256 < w.hi) (reg : m 203 = (t : ℤ))
    (paid : bits (t : ℤ) ≤ w.width) :
    ∃ u, Ticket.Path w reuseWrites (block refresh) m u 2 [] ∧ u 202 = (t : ℤ) := by
  have ticket : addressBits t ≤ (w.env 0).width := data_word paid
  have safe : safeBlock w refresh m := by
    simp [refresh, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, reg, ticket,
      show bits (0 : ℤ) = 0 from rfl]
    omega
  have written : writesIn reuseWrites refresh m := by
    simp [refresh, writesIn, Named.Op.lower, Op.writeAddress]
  refine ⟨_, Ticket.Path.block refresh safe written, ?_⟩
  simp [refresh, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, reg]

end CVPRelease.Lookup
