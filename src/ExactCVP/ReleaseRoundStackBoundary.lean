import ExactCVP.ReleaseRoundStackFixture

/-! # Closed runs, register exclusions, and layout tests for the round -/

namespace CVPRelease.RoundStack.Boundary

open LinftySVP.Algorithm (Program State Memory bits run run_add)
open TurnStack (Pushed Resumed pushOps popOps pushWrites popWrites)

theorem exclusions :
    226 ∈ bank.map Fin.val ∧ 227 ∈ bank.map Fin.val ∧
    226 ∉ TurnStack.outer.map Fin.val ∧ 227 ∉ TurnStack.outer.map Fin.val ∧
    209 ∉ bank.map Fin.val ∧ 212 ∉ bank.map Fin.val ∧
    217 ∉ bank.map Fin.val ∧ 225 ∉ bank.map Fin.val ∧
    ∀ i, 152 ≤ i → i ≤ 157 → i ∉ bank.map Fin.val := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_⟩
  intro i lo hi
  rw [mem_bank, RoundImage.fixed]
  omega

variable {P : Program} {s : State}

/-- The minimum frontier. At tick 119 the arguments are still active. At
tick 169 the test has destroyed every saved word. After the pop, 209 and
the arguments stay cleared while the bank and signed parent are restored. -/
theorem clobber (entry : TurnStack.Entry 265 s.mem) (live : s.halted = false)
    (here : Guest.Placed P s.pc (wrap body s.pc)) :
    ∃ a z t, run P 119 s = PMF.pure a ∧ Pushed 265 bank s.mem a.mem ∧
      (∀ i, 152 ≤ i → i ≤ 157 → a.mem i = s.mem i) ∧
      run P 169 s = PMF.pure z ∧ (∀ i ∈ erased.map Fin.val, z.mem i = 0) ∧
      run P 288 s = PMF.pure t ∧ t.pc = s.pc+288 ∧ t.halted = false ∧
      Resumed 265 bank s.mem answer t.mem ∧
      t.mem 217 = 303 ∧ t.mem 225 = 304 ∧ t.mem 212 = 304 ∧ t.mem 303 = -41 ∧
      Guest.Clean 304 t.mem ∧ t.mem 209 = 0 ∧ (∀ i, 152 ≤ i → i ≤ 157 → t.mem i = 0) ∧
      t.time ≤ s.time + (TurnStack.cost 303 (TurnStack.width bank s.mem) 119 +
        (Transfers.price clear 0 + TurnStack.cost 304 10 4) +
        TurnStack.cost 303 (max (TurnStack.width bank s.mem) (bits 304)) 119) := by
  obtain ⟨front, mid, last⟩ := RoundStack.split here
  obtain ⟨a, pre, saved⟩ := TurnStack.push_placed valid entry.high entry.cursor live front
  have apc : a.pc = slot s.pc := by rw [pre.next, TurnStack.push_length, steps]; rfl
  unfold popPC at last
  rw [← apc] at mid last
  obtain ⟨z, core, out, ptr, free, data, zero, spent⟩ := worker (saved.entry entry.clean) pre.live mid
  rw [← out.here] at last
  obtain ⟨t, paid, pop, stack⟩ := TurnStack.pop_placed valid saved out.returned out.live last
  obtain ⟨keepPtr, keepFree, high⟩ := pop.outputs valid
  have cleared (i : ℕ) (hi : i = 209 ∨ 152 ≤ i ∧ i ≤ 157) : t.mem i = 0 := by
    have miss : i ∉ bank.map Fin.val := by rw [mem_bank, RoundImage.fixed]; omega
    have untouched : i ∉ popWrites bank := by
      rw [TurnStack.mem_pop, TurnStack.mem_control]
      exact not_or.mpr ⟨by omega, fun hit => miss (List.mem_map.mpr hit)⟩
    rw [pop.frame i untouched]
    apply zero
    rw [erased, List.map_append, List.mem_append]
    right
    change i ∈ [152,153,154,155,156,157,209,212]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have one : run P 119 s = PMF.pure a := by
    have path := pre.run_eq
    rw [TurnStack.push_length, steps] at path
    exact path
  have two : run P 169 s = PMF.pure z := by
    rw [show 169 = 119+50 by rfl, run_add, one, PMF.pure_bind, core]
  refine ⟨a, z, t, one, saved, fun _ lo hi => raw saved lo hi, two, zero,
    ?_, ?_, paid.live, stack, keepPtr.trans ptr, keepFree.trans free, pop.cursor.trans free,
    (high _ (by decide)).trans data, ?_, cleared _ (.inl rfl),
    fun _ lo hi => cleared _ (.inr ⟨lo, hi⟩), ?_⟩
  · have path := paid.run_eq
    rw [TurnStack.pop_length, steps] at path
    rw [show 288 = 169+119 by rfl, run_add, two, PMF.pure_bind, path]
  · rw [paid.next, TurnStack.pop_length, steps, out.here, length, apc]
    rfl
  · obtain ⟨_, G, _, stop, _, _, clean, _⟩ := out.data
    have eq : G = 304 := Int.natCast_inj.mp (stop.symm.trans free)
    subst G
    exact fun i hi => (high i (by omega)).trans (clean i hi)
  · have h₁ := pre.time
    have h₂ := paid.time
    rw [TurnStack.push_length, steps, frame_end] at h₁
    rw [TurnStack.pop_length, steps, frame_end, free] at h₂
    exact (h₂.trans (Nat.add_le_add_right
      (spent.trans (Nat.add_le_add_right h₁ _)) _)).trans_eq (by simp only [Nat.add_assoc])

def host : Program := [.halt] ++ wrap body 1 ++ [.halt]

noncomputable def initial (parent junk : ℤ) : State :=
  let v : Memory := Finsupp.single 257 parent + Finsupp.single 212 265 +
    Finsupp.single 226 (-73) + Finsupp.single 227 91 + Finsupp.single 209 junk +
    Finsupp.single 152 junk + Finsupp.single 157 (-9) + Finsupp.single 171 49
  ⟨1, v, false, 17, LinftySVP.Algorithm.space v⟩

theorem signed (parent junk : ℤ) :
    ∃ a z t, run host 119 (initial parent junk) = PMF.pure a ∧
      a.mem 152 = junk ∧ a.mem 157 = -9 ∧ a.mem 265 = parent ∧
      a.mem 293 = -73 ∧ a.mem 294 = 91 ∧
      run host 169 (initial parent junk) = PMF.pure z ∧
      z.mem 226 = 0 ∧ z.mem 227 = 0 ∧ z.mem 212 = 0 ∧
      run host 288 (initial parent junk) = PMF.pure t ∧ t.pc = 289 ∧ t.halted = false ∧
      t.mem 257 = parent ∧ t.mem 226 = -73 ∧ t.mem 227 = 91 ∧ t.mem 171 = 49 ∧
      t.mem 209 = 0 ∧ t.mem 152 = 0 ∧ t.mem 157 = 0 ∧
      t.mem 217 = 303 ∧ t.mem 303 = -41 ∧ t.mem 225 = 304 ∧
      t.mem 212 = 304 ∧ Guest.Clean 304 t.mem := by
  let s := initial parent junk
  have entry : TurnStack.Entry 265 s.mem := by
    refine ⟨by decide, by simp [s, initial], ?_⟩
    intro i hi
    simp [s, initial, show 257 ≠ i by omega, show 212 ≠ i by omega,
      show 226 ≠ i by omega, show 227 ≠ i by omega, show 209 ≠ i by omega,
      show 152 ≠ i by omega, show 157 ≠ i by omega, show 171 ≠ i by omega]
  have site : Guest.Placed host s.pc (wrap body s.pc) := by
    intro i hi
    change i < (wrap body 1).length at hi
    change host[1+i]? = (wrap body 1)[i]?
    unfold host
    rw [List.getElem?_append_left (by rw [List.length_append, List.length_singleton]; omega),
      List.getElem?_append_right (by rw [List.length_singleton]; omega),
      List.length_singleton, Nat.add_sub_cancel_left]
  obtain ⟨a, z, t, first, saved, args, middle, zero, path, pc, live, done, ptr, free, cursor,
    data, clean, temp, dead, _⟩ := clobber entry rfl site
  refine ⟨a, z, t, first, ?_, ?_, ?_, ?_, ?_, middle, zero _ (by decide),
    zero _ (by decide), zero _ (by decide), path, pc, live, ?_, ?_, ?_, ?_, temp,
    dead 152 le_rfl (by decide), dead 157 (by decide) le_rfl, ptr, data, free, cursor, clean⟩
  · rw [args 152 le_rfl (by decide)]; simp [s, initial]
  · rw [args 157 (by decide) le_rfl]; simp [s, initial]
  · rw [saved.parent]; simp [s, initial]
  · have h : a.mem 293 = s.mem 226 := saved.words 27 (by decide)
    rw [h]; simp [s, initial]
  · have h : a.mem 294 = s.mem 227 := saved.words 28 (by decide)
    rw [h]; simp [s, initial]
  · rw [done.anchor]; simp [s, initial]
  · have h : t.mem 226 = s.mem 226 := done.bank bank[27] (List.getElem_mem (by decide))
    rw [h]; simp [s, initial]
  · have h : t.mem 227 = s.mem 227 := done.bank bank[28] (List.getElem_mem (by decide))
    rw [h]; simp [s, initial]
  · have h : t.mem 171 = s.mem 171 := done.bank bank[21] (List.getElem_mem (by decide))
    rw [h]; simp [s, initial]

#print axioms host
#print axioms exclusions
#print axioms clobber
#print axioms signed

end CVPRelease.RoundStack.Boundary
