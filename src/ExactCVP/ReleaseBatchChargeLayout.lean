import ExactCVP.ReleaseBatchChargePlaced

/-!
# A concrete placement with adjacent buffers

These witnesses show the entry conditions can be met for every projected
request at a common code site. They describe the start of each interval.
There is no claim about the time to prepare the next request.
-/

namespace CVPRelease.BatchCharge

open LinftySVP.Algorithm (Program State Memory init loadBits loadBits_bit)
open Spec (Basis svpBits)
open InputBounds (History W)
open CVP.Parameters (Cost)
open ShortBits (cap)

variable {m n r pc L : ℕ} {H S : Program} {B : Basis m n}
  {x : Greedy.Tapes n} {U : Cost}

/-- Relocate the same program between any two caller fragments. -/
def host (pre S post : Program) : Program := pre ++ Dyn.program pre.length S ++ post

theorem host_placed (pre S post : Program) :
    Guest.Placed (host pre S post) pre.length (Dyn.program pre.length S) := by
  intro i hi
  unfold host
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private theorem well_start (mem : Memory) (pc time : ℕ) :
    LinftySVP.Algorithm.WellFormed { init mem with pc := pc, time := time } := le_rfl

/-- Only the argument registers and request are initialized below the bank.
In particular the saved pair, the parser scratch, the rows and the entire
space for exported and decoded data can have arbitrary prior contents. -/
theorem adjacent (pl : Guest.Placed H pc (Dyn.program pc S))
    (Q : Basis m r) (pos : 0 < r) (len : r ≤ (svpBits Q).length)
    (k time : ℕ) (dirty : ℕ → ℤ) :
    let l := (svpBits Q).length
    let p := 258 + k*r
    let out := p + 1 + l
    let d := out + 1 + cap l
    let f := d + cap l
    ∃ s : State, Entry H S f p out d 258 k s Q ∧ s.pc = pc ∧ s.time = time ∧
      ∀ a < f, a ∉ ({12, 13, 125, 126, 216, 220, 228} : Finset ℕ) →
        (a < p ∨ out ≤ a) → s.mem a = dirty a := by
  intro l p out d f
  let word (a : ℕ) : ℤ :=
    if a = 12 then r
    else if a = 13 then d
    else if a = 125 then k
    else if a = 126 then 258
    else if a = 216 then out
    else if a = 220 then f
    else if a = 228 then p
    else if p ≤ a ∧ a < out then loadBits (svpBits Q) (a-p)
    else dirty a
  let mem : Memory := Finsupp.onFinset (Finset.range f)
    (fun a => if a < f then word a else 0)
    (by intro a ha; rw [Finset.mem_range]; by_contra h; simp [h] at ha)
  let s : State := { init mem with pc := pc, time := time }
  have high : 258 ≤ p := Nat.le_add_right ..
  have bound : out < f := by unfold f d; omega
  have low (a : ℕ) (ha : a < f) : s.mem a = word a := by
    change mem a = _
    simp [mem, ha]
  have payload (a : ℕ) (ha : p ≤ a) (hb : a < out) :
      s.mem a = loadBits (svpBits Q) (a-p) := by
    rw [low _ (hb.trans bound)]
    simp only [word]
    simp [show a ≠ 12 by omega, show a ≠ 13 by omega, show a ≠ 125 by omega,
      show a ≠ 126 by omega, show a ≠ 216 by omega, show a ≠ 220 by omega,
      show a ≠ 228 by omega, ha, hb]
  have header : s.mem p = (l : ℤ) := by
    rw [payload _ le_rfl (by unfold out; omega), Nat.sub_self, LinftySVP.Algorithm.loadBits_header]
  have tags : Pilot.B.Tagged s.mem (p+1) (svpBits Q) := by
    intro i
    have lt : i.val < l := i.isLt
    rw [payload _ (by omega) (by unfold out; omega), show p+1+i.val-p = 1+i.val by omega]
    exact loadBits_bit (svpBits Q) i
  have clean : Guest.Clean f s.mem := by
    intro a ha
    change mem a = _
    simp [mem, Nat.not_lt.mpr ha]
  have regs (a : ℕ) (ha : a ≤ 228) : s.mem a = word a :=
    low a (by unfold out at bound; omega)
  have st : Decode.Start f p out d r s (svpBits Q) := by
    refine ⟨⟨⟨rfl, well_start mem pc time, ?_, ?_, by unfold out at bound; omega, by omega,
      bound.le, header, tags, clean⟩, ?_, le_rfl, Nat.le_add_right ..⟩,
      high, pos, len, ?_, ?_, le_rfl, le_rfl⟩
    all_goals rw [regs _ (by decide)]; rfl
  refine ⟨s, ⟨st, le_rfl, le_rfl, ?_, ?_, pl⟩, rfl, rfl, ?_⟩
  · rw [regs _ (by decide)]; rfl
  · rw [regs _ (by decide)]; rfl
  · intro a ha skip other
    rw [low _ ha]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at skip
    obtain ⟨h12, h13, h125, h126, h216, h220, h228⟩ := skip
    simp [word, h12, h13, h125, h126, h216, h220, h228, show ¬(p ≤ a ∧ a < out) by omega]

/-- For this particular layout all buffer addresses fit in a polynomial.
The general pricing theorem only assumes small binary widths. -/
def bufferLimit : Cost := fun _ L => 260 + 4 * W L

theorem bufferLimit_bits : SvcRate.SmallBits bufferLimit :=
  LinkRate.addressBits_rate ((LinkRate.const_rate 260).add (LinkRate.scale_rate 4 InputBounds.W_rate))

/-- Every batch can use this site. The state before each call can have a
different initial time and different dirt throughout its entire row area. -/
theorem entries (path : History B S U x L) (pl : Guest.Placed H pc (Dyn.program pc S))
    (time : Fin n → ℕ) (dirty : Fin n → ℕ → ℤ) :
    ∃ (s : Fin n → State) (f p out d : Fin n → ℕ),
      (∀ i : Fin n, Entry H S (f i) (p i) (out i) (d i) 258 (Driver.rounds n)
        (s i) (Greedy.query B x i)) ∧
      (∀ i, f i ≤ bufferLimit n L) ∧ (∀ i, p i ≤ bufferLimit n L) ∧
      ∀ i, (s i).pc = pc ∧ (s i).time = time i ∧
        ∀ a, 258 ≤ a → a < p i → (s i).mem a = dirty i a := by
  let l (i : Fin n) := (svpBits (Greedy.query B x i)).length
  let p (i : Fin n) := 258 + Driver.rounds n * (n-i.val)
  let out (i : Fin n) := p i + 1 + l i
  let d (i : Fin n) := out i + 1 + cap (l i)
  let f (i : Fin n) := d i + cap (l i)
  have size (i : Fin n) : p i ≤ f i ∧ f i ≤ bufferLimit n L := by
    have count : Driver.rounds n * (n-i.val) ≤ W L := by
      rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_right _ (Nat.sub_le ..)).trans path.calls
    have len : l i ≤ W L := (path.steps i).request.length
    have quota : cap (l i) ≤ W L := (path.steps i).request.quota
    unfold bufferLimit f d out p
    omega
  have rank (i : Fin n) : n-i.val ≤ l i := by
    have h : 4 * (n-i.val) + 4 ≤ l i := ShortBits.rank_cost _ (path.steps i).request.legal
    omega
  choose s st here start untouched using fun i : Fin n =>
    adjacent pl (Greedy.query B x i) (path.steps i).request.positive (rank i)
      (Driver.rounds n) (time i) (dirty i)
  refine ⟨s, f, p, out, d, st, fun i => (size i).2, fun i => (size i).1.trans (size i).2, ?_⟩
  intro i
  refine ⟨here i, start i, ?_⟩
  intro a lo hi
  exact untouched i a (hi.trans_le (size i).1) (by simp; omega) (.inl hi)

#print axioms host
#print axioms host_placed
#print axioms well_start
#print axioms adjacent
#print axioms bufferLimit
#print axioms bufferLimit_bits
#print axioms entries

end CVPRelease.BatchCharge
