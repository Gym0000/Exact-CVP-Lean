import ExactCVP.Base
import ExactCVP.HashRecord
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

open HashRAM

/-- Fixed code for all dimensions. The three runtime loops count records,
matrix rows, and columns, respectively. -/
def hashCode : Text := .seq (block recordInit) (.whilePos r[40] recordBody)

theorem hashCode_clean : coinFree (lowered hashCode) = true := rfl

namespace HashRAM

def recordInv {u n k : ℕ} (e : Fin k → Bool) (a : Fin k → Fin n → Bool)
    (x : Fin u → Fin n → Bool) (xp l r i : ℕ) (s : Memory) : Prop :=
  cursor u n xp i s ∧ ∀ j : Fin u, j.val < i →
    s (l+j.val) = (hash a (x j) : ℤ) ∧
    s (r+j.val) = (Nat.xor (hash a (x j)) (mask e) : ℤ)

theorem record_stable {u n k xp l r i : ℕ} {e : Fin k → Bool}
    {a : Fin k → Fin n → Bool} {x : Fin u → Fin n → Bool} {s : Memory}
    (ll : 256 < l) (rr : 256 < r) (inv : recordInv e a x xp l r i s) :
    recordInv e a x xp l r i (s.update ctl 1) := by
  constructor
  · simpa [cursor, Finsupp.update_apply, ctl_eq] using inv.1
  · intro j hj
    have pl : l+j.val ≠ 256 := by omega
    have pr : r+j.val ≠ 256 := by omega
    simpa [Finsupp.update_apply, ctl_eq, pl, pr] using inv.2 j hj

theorem record_round {w : Window} {m s : Memory} {u n k ep ap xp l r : ℕ}
    {e : Fin k → Bool} {a : Fin k → Fin n → Bool} {x : Fin u → Fin n → Bool}
    (lo : 256 < ep) (he : ep+k ≤ ap) (ha : ap+k*n ≤ xp)
    (hx : xp+u*n ≤ l) (hl : l+u ≤ r) (hr : r+u ≤ w.hi) (keys : 2^k ≤ w.hi)
    (rn : m 201 = (n : ℤ)) (rk : m 203 = (k : ℤ))
    (re : m 206 = (ep : ℤ)) (ra : m 207 = (ap : ℤ))
    (rl : m 209 = (l : ℤ)) (rr : m 210 = (r : ℤ))
    (te : Tagged m ep (List.ofFn e)) (ta : Tagged m ap (flat a)) (tx : Tagged m xp (flat x))
    (i : Fin u) (f : SameOutside (temps ∪ rg l u ∪ rg r u) m s)
    (inv : recordInv e a x xp l r i.val s) :
    Runs w recordBody s (rowTicks k n + (5+2)) (temps ∪ rg l u ∪ rg r u)
      (recordInv e a x xp l r (i.val+1)) := by
  have reg (d : ℕ) (hd : 200 ≤ d) (hd' : d < 256) : s d = m d := by
    apply f
    simp only [Finset.mem_union, mem_temps, mem_rg]
    omega
  have away (d : ℕ) (hd : 256 < d) (hd' : d < l) :
      d ∉ temps ∪ rg l u ∪ rg r u := by
    simp only [Finset.mem_union, mem_temps, mem_rg]
    omega
  have em := bitsAt_frame (ofFn_bits te) f (fun j => away _ (by omega) (by omega))
  have matrix (j : Fin k) : bitsAt s (ap+j.val*n) (a j) := by
    have bd := rowEnd j ha
    exact bitsAt_frame (flat_bits ta j) f (fun t => away _ (by omega) (by omega))
  have bd := rowEnd i hx
  have input := bitsAt_frame (flat_bits tx i) f (fun t => away _ (by omega) (by omega))
  have run := record_run i lo he ha hx hl hr keys
    ((reg 201 (by decide) (by decide)).trans rn) ((reg 203 (by decide) (by decide)).trans rk)
    ((reg 206 (by decide) (by decide)).trans re) ((reg 207 (by decide) (by decide)).trans ra)
    ((reg 209 (by decide) (by decide)).trans rl) ((reg 210 (by decide) (by decide)).trans rr)
    em matrix input inv.1
  have sub : temps ∪ ({l+i.val, r+i.val} : Finset ℕ) ⊆ temps ∪ rg l u ∪ rg r u := by
    intro d hd
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg, mem_temps] at hd ⊢
    omega
  apply run.mono sub le_rfl
  rintro z fr ⟨cur, out⟩
  refine ⟨cur, ?_⟩
  intro j hj
  by_cases eq : j = i
  · subst j
    exact out
  · have ne : j.val ≠ i.val := fun h => eq (Fin.ext h)
    have prev := inv.2 j (by omega)
    have left : z (l+j.val) = s (l+j.val) := by
      apply fr
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_temps]
      omega
    have right : z (r+j.val) = s (r+j.val) := by
      apply fr
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_temps]
      omega
    exact ⟨left.trans prev.1, right.trans prev.2⟩

/-- Includes three control steps per completed round and three per loop exit. -/
def hashTicks (u n k : ℕ) : ℕ := 4 + (u*((rowTicks k n + (5+2))+3)+3)

theorem hashTicks_bound (u n k : ℕ) :
    hashTicks u n k ≤ (u+1)*(n+1)*(k+1)*22 := by
  unfold hashTicks rowTicks
  ring_nf
  omega

/-- The execution bound before rounding up to a product. Input arrays may
have gaps, and no scratch or output cell needs any initial value. -/
theorem hash_run_exact {w : Window} {m : Memory} {u n k ep ap xp l r : ℕ}
    {e : Fin k → Bool} {a : Fin k → Fin n → Bool} {x : Fin u → Fin n → Bool}
    (lo : 256 < ep) (he : ep+k ≤ ap) (ha : ap+k*n ≤ xp)
    (hx : xp+u*n ≤ l) (hl : l+u ≤ r) (hr : r+u ≤ w.hi) (keys : 2^k ≤ w.hi)
    (rn : m 201 = (n : ℤ)) (ru : m 202 = (u : ℤ)) (rk : m 203 = (k : ℤ))
    (re : m 206 = (ep : ℤ)) (ra : m 207 = (ap : ℤ)) (rx : m 208 = (xp : ℤ))
    (rl : m 209 = (l : ℤ)) (rr : m 210 = (r : ℤ))
    (te : Tagged m ep (List.ofFn e)) (ta : Tagged m ap (flat a)) (tx : Tagged m xp (flat x)) :
    Runs w hashCode m (hashTicks u n k) (temps ∪ rg l u ∪ rg r u)
      (fun z => KeysAt z l (fun i => hash a (x i)) ∧
        KeysAt z r (fun i => Nat.xor (hash a (x i)) (mask e))) := by
  have room : 256 < w.hi := by omega
  have hi : u ≤ w.hi := by omega
  have start := recordInit_run n room hi (by omega) ru rx
  have sub : temps ⊆ temps ∪ rg l u ∪ rg r u :=
    Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  unfold hashCode hashTicks
  apply seq_sub start sub
  intro y fy h
  have init : recordInv e a x xp l r 0 y := ⟨h, fun j hj => by omega⟩
  have loop : Runs w (.whilePos r[40] recordBody) y (u*((rowTicks k n + (5+2))+3)+3)
      (temps ∪ rg l u ∪ rg r u) (recordInv e a x xp l r u) := by
    apply forward (I := recordInv e a x xp l r) room (sub ctl_mem_temps) hi init
    · exact fun _ _ h => h.1.1
    · exact fun _ _ h => record_stable (by omega) (by omega) h
    · intro i s fs inv
      exact record_round lo he ha hx hl hr keys rn rk re ra rl rr te ta tx i
        ((fy.mono sub).trans fs) inv
  apply loop.result
  intro z _ h
  exact ⟨fun i => (h.2 i i.isLt).1, fun i => (h.2 i i.isLt).2⟩

end HashRAM

/-- Hash all records in a fixed RAM program. The descriptor's capacity word
at 204 is preserved. The loops only read the dimensions and base pointers. -/
theorem hash_run {w : Window} {m : Memory} {u n k C ep ap xp l r : ℕ}
    {e : Fin k → Bool} {a : Fin k → Fin n → Bool} {x : Fin u → Fin n → Bool}
    (hu : 0 < u) (hc : C = 2^k) (hcu : C ≤ u)
    (rn : m 201 = (n : ℤ)) (ru : m 202 = (u : ℤ)) (rk : m 203 = (k : ℤ))
    (rc : m 204 = (C : ℤ)) (re : m 206 = (ep : ℤ)) (ra : m 207 = (ap : ℤ))
    (rx : m 208 = (xp : ℤ)) (rl : m 209 = (l : ℤ)) (rr : m 210 = (r : ℤ))
    (te : Tagged m ep (List.ofFn e)) (ta : Tagged m ap (flat a)) (tx : Tagged m xp (flat x))
    (lo : 257 < ep) (he : ep+k = ap) (ha : ap+k*n = xp)
    (hx : xp+u*n ≤ l) (hl : l+u = r) (hr : r+u ≤ w.hi) :
    Runs w hashCode m ((u+1)*(n+1)*(k+1)*22) (temps ∪ rg l u ∪ rg r u)
      (fun z => KeysAt z l (fun i => hash a (x i)) ∧
        KeysAt z r (fun i => Nat.xor (hash a (x i)) (mask e))) := by
  have rp : 0 < r := by
    rw [← hl]
    exact hu.trans_le (Nat.le_add_left _ _)
  have cap : m 204 < (w.hi : ℤ) := by
    rw [rc]
    exact_mod_cast hcu.trans_lt ((Nat.lt_add_of_pos_left rp).trans_le hr)
  have path := hash_run_exact (by omega) he.le ha.le hx hl.le hr (by omega)
    rn ru rk re ra rx rl rr te ta tx
  exact path.mono (Finset.Subset.refl _) (hashTicks_bound u n k) (fun _ _ h => h)

/-- Descriptor interface for composition with the next stage. All thirteen
descriptor words survive, including those unused by the hash loops. -/
theorem hash_run_desc {w : Window} {m : Memory} {u n k Q ep ap xp l r h j out : ℕ}
    {e : Fin k → Bool} {a : Fin k → Fin n → Bool} {x : Fin u → Fin n → Bool}
    (hcu : 2^k ≤ u) (hd : desc m u n k Q ep ap xp l r h j out)
    (te : Tagged m ep (List.ofFn e)) (ta : Tagged m ap (flat a)) (tx : Tagged m xp (flat x))
    (lo : 257 < ep) (he : ep+k = ap) (ha : ap+k*n = xp)
    (hx : xp+u*n ≤ l) (hl : l+u = r) (hr : r+u ≤ w.hi) :
    Runs w hashCode m ((u+1)*(n+1)*(k+1)*22) (temps ∪ rg l u ∪ rg r u)
      (fun z => desc z u n k Q ep ap xp l r h j out ∧
        KeysAt z l (fun i => hash a (x i)) ∧
        KeysAt z r (fun i => Nat.xor (hash a (x i)) (mask e))) := by
  have hu : 0 < u := (Nat.pow_pos (by decide : 0 < 2)).trans_le hcu
  have hd' := hd
  obtain ⟨rn, ru, rk, rc, _, re, ra, rx, rl, rr, _⟩ := hd'
  apply (hash_run hu rfl hcu rn ru rk rc re ra rx rl rr te ta tx lo he ha hx hl hr).result
  intro z fr keys
  refine ⟨?_, keys⟩
  have keep (d : ℕ) (low : 200 ≤ d) (high : d < 256) : z d = m d := by
    apply fr
    simp only [Finset.mem_union, mem_temps, mem_rg]
    omega
  simp (disch := decide) only [desc, keep]
  exact hd

end Pilot.B
