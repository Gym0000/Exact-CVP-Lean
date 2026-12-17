import ExactCVP.ReleaseDecodeCursor

/-!
# Store witnesses

Final word equality alone would not distinguish a store from an old
word with the same value. Track the store cursor through the actual
fetches. At offset 19 the store has happened and the increment is next.
-/

namespace CVPRelease.Decode

open LinftySVP.Algorithm (Program State Memory Instr run run_one run_add step_deterministic)
open LinftySVP.Algorithm.Structured (At)
open CVPBase.Encoding (Signed)
open CVPRelease.Flow Simulation ShortBits

variable {P G : Program} {s t v : State} {m : Memory} {e a b r k j d F n p out T C : ℕ}
  {i : Instr} {xs tail : List Bool} {fs : List Signed} {g : Memory}

/-- An occurrence of a store within the given interval, with the actual
pre-step state and a live fetch of the writing instruction. -/
def Stored (P : Program) (s : State) (k a : ℕ) (z : ℤ) : Prop :=
  ∃ l < k, ∃ u ∈ (run P l s).support, u.halted = false ∧
    P[u.pc]? = some (.store 7 5) ∧ u.mem 7 = ↑a ∧ u.mem 5 = z

theorem Stored.extend {z : ℤ} (h : Stored P s k a z) (le : k ≤ j) : Stored P s j a z := by
  obtain ⟨l, lt, rest⟩ := h
  exact ⟨l, lt.trans_le le, rest⟩

theorem Stored.prepend {z : ℤ} (h : Stored P t k a z) (ht : t ∈ (run P j s).support) :
    Stored P s (j+k) a z := by
  obtain ⟨l, lt, u, hu, rest⟩ := h
  refine ⟨j+l, by omega, u, ?_, rest⟩
  rw [run_add]
  exact (PMF.mem_support_bind_iff ..).mpr ⟨t, ht, hu⟩

private def cursorEnd (e : ℕ) (s : State) : ℤ :=
  s.mem 7 + if s.pc = e+19 then 1 else 0

/-- Ordinary instructions neither write the cursor nor jump into the
middle of the commit. -/
private def ordinary : Instr → Bool
  | .const d _ | .add d _ _ | .sub d _ _ | .mul d _ _ | .ediv d _ _ | .emod d _ _
  | .load d _ => decide (d ≠ 7 ∧ d < 257)
  | .jmpPos _ target => decide (target ≠ 19)
  | _ => false

private theorem classification (r : Fin 36) :
    let op := (Parse.Dynamic.image 0)[r.val]'(by rw [Parse.Dynamic.image_length]; exact r.isLt)
    (r.val = 18 ∧ op = .store 7 5) ∨ (r.val = 19 ∧ op = .add 7 7 8) ∨
    (r.val ≠ 18 ∧ r.val ≠ 19 ∧ ordinary op = true) := by
  revert r
  decide

private theorem ordinary_step (hi : ordinary i = true) (r18 : r ≠ 18) (r19 : r ≠ 19)
    (pos : s.pc = e+r) (live : s.halted = false) (hit : P[s.pc]? = some (relocate e i))
    (move : t ∈ (run P 1 s).support) (ha : 257 ≤ a) :
    cursorEnd e t = cursorEnd e s ∧ t.mem a = s.mem a := by
  have nh : relocate e i ≠ .halt := by cases i <;> simp_all [ordinary, relocate]
  have det : ∀ z, relocate e i ≠ .randBit z := by cases i <;> simp_all [ordinary, relocate]
  rw [run_one, step_deterministic _ _ _ live hit nh det, PMF.mem_support_pure_iff] at move
  subst t
  let v := (relocate e i).exec s.pc s.mem
  have same : v.1 ≠ e+19 ∧ v.2 7 = s.mem 7 ∧ v.2 a = s.mem a := by
    unfold v
    cases i with
    | jmpPos reg target =>
      simp only [ordinary, decide_eq_true_eq] at hi
      simp only [relocate, FasterSVP.RAM.Instr.exec]
      split <;> simp <;> omega
    | const w _ | add w _ _ | sub w _ _ | mul w _ _ | ediv w _ _ | emod w _ _ | load w _ =>
      simp only [ordinary, decide_eq_true_eq] at hi
      simp [relocate, FasterSVP.RAM.Instr.exec, Finsupp.update_apply, hi.1.symm,
        show a ≠ w by omega]
      omega
    | _ => contradiction
  change v.2 7 + (if v.1 = e+19 then (1 : ℤ) else 0) = cursorEnd e s ∧ v.2 a = s.mem a
  rw [cursorEnd, ite_eq_right same.1, ite_eq_right (show s.pc ≠ e+19 by omega), same.2.1]
  exact ⟨rfl, same.2.2⟩

private theorem progress (pl : At P s.pc (Parse.Dynamic.image s.pc))
    (live : s.halted = false) (ptr : s.mem 1 = ↑a) (len : s.mem 0 = ↑xs.length)
    (dst : s.mem 7 = ↑d) (lo : 257 ≤ d)
    (p : Parse.Dynamic.Returned P s d a F xs fs tail j v)
    (le : k ≤ j) (ht : t ∈ (run P k s).support) (hb : d ≤ b)
    (passed : (b : ℤ) < cursorEnd s.pc t) : Stored P s k b (t.mem b) := by
  induction k generalizing t with
  | zero =>
    obtain rfl : t = s := (PMF.mem_support_pure_iff ..).mp ht
    simp [cursorEnd, dst] at passed
    omega
  | succ k ih =>
    rw [run_add] at ht
    obtain ⟨u, hu, move⟩ := (PMF.mem_support_bind_iff ..).mp ht
    have ul := (p.prefix_bounds (show k ≤ j by omega) hu).1
    have ctr := store_controls pl live ptr len dst lo p (show k ≤ j by omega) hu
    obtain ⟨low, high⟩ := confined p.steps live pl le hu
    obtain ⟨r, pos⟩ := Nat.exists_eq_add_of_le low
    rw [Parse.Dynamic.text_size] at high
    have fit : r < 36 := by omega
    let op := (Parse.Dynamic.image 0)[r]'(by rw [Parse.Dynamic.image_length]; exact fit)
    have fetch : P[u.pc]? = some (relocate s.pc op) := by
      have rel : Parse.Dynamic.image s.pc = (Parse.Dynamic.image 0).map (relocate s.pc) := rfl
      rw [pos, pl r (by rw [Parse.Dynamic.image_length]; exact fit), rel, List.getElem?_map,
        List.getElem?_eq_getElem (by rw [Parse.Dynamic.image_length]; exact fit)]
      rfl
    have info : (r = 18 ∧ op = .store 7 5) ∨ (r = 19 ∧ op = .add 7 7 8) ∨
        (r ≠ 18 ∧ r ≠ 19 ∧ ordinary op = true) := classification ⟨r, fit⟩
    suffices done : (cursorEnd s.pc t = cursorEnd s.pc u ∧ t.mem b = u.mem b) ∨
        ((b : ℤ) < cursorEnd s.pc u ∧ t.mem b = u.mem b) ∨
        (P[u.pc]? = some (.store 7 5) ∧ u.mem 7 = ↑b ∧ u.mem 5 = t.mem b) by
      rcases done with ⟨same, val⟩ | ⟨lt, val⟩ | found
      · rw [val]
        exact (ih (by omega) hu (by omega)).extend (by omega)
      · rw [val]
        exact (ih (by omega) hu lt).extend (by omega)
      · exact ⟨k, by omega, u, hu, ul, found⟩
    rcases info with ⟨rfl, store⟩ | ⟨rfl, inc⟩ | ⟨x, y, good⟩
    · rw [store] at fetch
      change P[u.pc]? = some (.store 7 5) at fetch
      rw [run_one, step_deterministic _ _ _ ul fetch (by simp) (by simp),
        PMF.mem_support_pure_iff] at move
      subst t
      change (b : ℤ) < u.mem.update (u.mem 7).toNat (u.mem 5) 7 +
        (if u.pc+1 = s.pc+19 then 1 else 0) at passed
      rw [Finsupp.update_apply, ite_eq_right (show 7 ≠ (u.mem 7).toNat by omega),
        ite_eq_left (by omega)] at passed
      by_cases eq : u.mem 7 = ↑b
      · refine Or.inr (Or.inr ⟨fetch, eq, ?_⟩)
        change u.mem 5 = u.mem.update (u.mem 7).toNat (u.mem 5) b
        simp [eq]
      · refine Or.inr (Or.inl ⟨by unfold cursorEnd; split <;> omega, ?_⟩)
        change u.mem.update (u.mem 7).toNat (u.mem 5) b = _
        rw [Finsupp.update_apply, ite_eq_right (by omega)]
    · rw [inc] at fetch
      change P[u.pc]? = some (.add 7 7 8) at fetch
      rw [run_one, step_deterministic _ _ _ ul fetch (by simp) (by simp),
        PMF.mem_support_pure_iff] at move
      subst t
      refine Or.inl ⟨?_, ?_⟩
      · change u.mem.update 7 (u.mem 7 + u.mem 8) 7 +
          (if u.pc+1 = s.pc+19 then (1 : ℤ) else 0) = cursorEnd s.pc u
        simp [cursorEnd, pos, ctr.2 (by omega)]
      · change u.mem.update 7 (u.mem 7 + u.mem 8) b = _
        simp [Finsupp.update_apply, show b ≠ 7 by omega]
    · exact Or.inl (ordinary_step good x y pos ul fetch move (by omega))

/-- Every committed value has an actual store occurrence in this suffix,
including zeros and values equal to the prior contents. -/
theorem Returned.stored (h : Returned P F out d n C g s t fs tail j)
    (i : ℕ) (hi : i < fs.length) : Stored P s j (d+i) (t.mem (d+i)) := by
  obtain ⟨u, w, k, st, rfl⟩ := h.stages
  obtain ⟨ptr, len, dst, _⟩ := h.source.prepared st.init
  have up : u.pc = s.pc + 4 := st.init.pc
  have pl : At P u.pc (Parse.Dynamic.image u.pc) := by rw [up]; exact (image_parts h.placed).2.1
  have last : (d+i : ℕ) < cursorEnd u.pc w := by
    rw [cursorEnd, st.parse.result.next]
    split <;> omega
  have mid := progress pl st.init.live ptr len dst h.source.layout.dst st.parse le_rfl
    (show w ∈ (run P k u).support by rw [st.parse.law]; simp) (Nat.le_add_right ..) last
  have first : u ∈ (run P 4 s).support := by
    rw [show run P 4 s = PMF.pure u from st.init.span.run]; simp
  have low := h.source.layout.dst
  rw [st.check.frame _ (by simp; omega)]
  exact (mid.prepend first).extend (by omega)

/-- The prefix reaching a store and the continuation from that very
pre-store state both have positive support. In particular the final
state here belongs to the same physical execution as the store. -/
theorem Run.store_on_path {ν : PMF (Exit Mark)} {y : Exit Mark}
    (r : Run P G F p out d n s xs T ν) (hy : y ∈ ν.support) (i : ℕ)
    (hi : i < (y.state.mem 11).toNat) :
    ∃ l < y.ticks, ∃ u ∈ (run P l s).support, u.halted = false ∧
      P[u.pc]? = some (.store 7 5) ∧ u.mem 7 = ↑(d+i) ∧
      u.mem 5 = y.state.mem (d+i) ∧ y.state ∈ (run P (y.ticks-l) u).support := by
  obtain ⟨_, gate, link⟩ := r.linked
  obtain ⟨z, hz, _, fs, _, k, h, size⟩ := link y hy
  rw [h.result.parsed.count, Int.toNat_natCast] at hi
  obtain ⟨l, lt, u, hu, live, hit, addr, val⟩ := h.stored i hi
  obtain ⟨w, hw, path⟩ := LinftySVP.Algorithm.run_support_extend P z.state u lt.le hu
  rw [h.law, PMF.mem_support_pure_iff] at hw
  subst w
  refine ⟨z.ticks + l, by omega, u, ?_, live, hit, addr, val, ?_⟩
  · rw [run_add]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨z.state, gate.physical.physical z hz, hu⟩
  · rw [size, Nat.add_sub_add_left]
    exact path

/-- The witness can be observed from the original random call, before
its own physical return time, for every accepted coordinate. -/
theorem Run.stored {ν : PMF (Exit Mark)} {y : Exit Mark}
    (r : Run P G F p out d n s xs T ν) (hy : y ∈ ν.support) (ok : y.state.mem 2 = 1)
    (i : Fin n) : Stored P s y.ticks (d+i.val) (y.state.mem (d+i.val)) := by
  have count := (r.accepted hy ok).2.2.1
  obtain ⟨l, lt, u, hu, live, hit, addr, val, _⟩ := r.store_on_path hy i.val
    (by rw [count, Int.toNat_natCast]; exact i.isLt)
  exact ⟨l, lt, u, hu, live, hit, addr, val⟩

#print axioms Returned.stored
#print axioms Run.store_on_path
#print axioms Run.stored

end CVPRelease.Decode
