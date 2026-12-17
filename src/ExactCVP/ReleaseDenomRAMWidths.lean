import ExactCVP.ReleaseDenomRAMJournal

/-!
# Sharp bounds at every write

No bound on an untouched word is valid for an arbitrary caller. The theorems
bound every new value, even one written back unchanged. The only additional
width beyond arithmetic is the length of a physical address.
-/

namespace CVPRelease.DenomRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At fragment SameOutside)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget WritePrefix)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun)

variable {P : Program} {x y : State} {W : Window} {m u : Memory}
  {s dst l w : ℕ} {q : Fin l → Pair}

variable {a b k : ℕ} {es : List Effect}

/-- A countdown emits exactly its body records and the control transfers. -/
theorem mem_loopEffects {f : Fin l → List Effect} {hk : k ≤ l} {e : Effect} :
    e ∈ loopEffects f k hk ↔
      e = none ∨ e = some (256,1) ∨ ∃ i : Fin l, i.val < k ∧ e ∈ f i := by
  induction k with
  | zero => simp [loopEffects, or_comm]
  | succ k ih =>
    rw [loopEffects, List.mem_append, List.mem_append, List.mem_append, ih]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h | h | (h | h) | h | h | ⟨i,hi,h⟩)
      · exact .inl h
      · exact .inr (.inr ⟨⟨k,hk⟩, by simp, h⟩)
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨i,by omega,h⟩)
    · rintro (h | h | ⟨i,hi,h⟩)
      · exact .inl h
      · exact .inr (.inr (.inl (.inl h)))
      · by_cases eq : i.val = k
        · have he : i = ⟨k,hk⟩ := Fin.ext eq
          exact .inr (.inl (he ▸ h))
        · exact .inr (.inr (.inr (.inr (.inr ⟨i,by omega,h⟩))))

theorem journal_all {ok : Effect → Prop}
    (test : ok none) (control : ok (some (256,1))) (one : ok (some (20,1)))
    (count : ok (some (21,↑l))) (init : ok (some (220,1)))
    (factor : ∀ i, ∀ e ∈ factorEffects s q i, ok e)
    (scale : ∀ i, ∀ e ∈ scaleEffects s dst q i, ok e) :
    ∀ e ∈ journal s dst q, ok e := by
  rw [journal, List.forall_mem_append, firstEffects, secondEffects, List.forall_mem_append,
    List.forall_mem_append]
  refine ⟨⟨by simp [one, count, init], ?_⟩, ⟨by simp [count], ?_⟩⟩
  · intro e he
    rcases mem_loopEffects.mp he with rfl | rfl | ⟨i, _, h⟩
    · exact test
    · exact control
    · exact factor i _ h
  · intro e he
    rcases mem_loopEffects.mp he with rfl | rfl | ⟨i, _, h⟩
    · exact test
    · exact control
    · exact scale i _ h

def Small (b : ℕ) : Effect → Prop
  | none => True
  | some (_,v) => bits v ≤ b

/-- The allowance is independent of the location of the code. -/
def tempBits (s dst l w : ℕ) :=
  max (workBits l w) (addrLen (max (s+2*l) (dst+l)))

theorem journal_small (q : Fin l → Pair)
    (data : payload q ≤ b) (src : addressBits (s+2*l) ≤ b) (out : addressBits (dst+l) ≤ b) :
    ∀ e ∈ journal s dst q, Small b e := by
  have unit : bits (1 : ℤ) ≤ b := (le_max_left 1 _).trans data
  have addr (a : ℕ) (ha : a ≤ s+2*l) : bits (a : ℤ) ≤ b := (Nat.size_le_size ha).trans src
  have index (i : Fin l) : ∀ e ∈ addrEffects s i.val, Small b e := by
    simp only [addrEffects, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨addr _ (by omega), addr _ (by omega), addr _ (by omega), addr _ (by omega)⟩
  refine journal_all (ok := Small b) trivial unit unit (addr l (by omega)) unit ?_ ?_
  · intro i
    rw [factorEffects, List.forall_mem_append]
    refine ⟨index i, ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨(pair_bits q i).2.trans data, (suffix_bits q i.val).trans data⟩
  · intro i
    rw [scaleEffects, List.forall_mem_append]
    refine ⟨index i, ?_⟩
    have div : bits ((product q / (q i).den : ℕ) : ℤ) ≤ b := by
      rw [Int.natCast_ediv]
      exact (quotient_bits q i).trans data
    have slot : bits ((dst+i.val : ℕ) : ℤ) ≤ b :=
      (Nat.size_le_size (Nat.add_le_add_left i.isLt.le dst)).trans out
    simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨⟨(pair_bits q i).2.trans data, (pair_bits q i).1.trans data,
      div, (scaled_bits q i).trans data⟩, slot, (scaled_bits q i).trans data⟩

theorem temp_small (s dst : ℕ) (fit : Fits w q) :
    ∀ e ∈ journal s dst q, Small (tempBits s dst l w) e := by
  rw [tempBits, addrLen_eq]
  exact journal_small q ((payload_le fit).trans (le_max_left ..))
    ((Nat.size_le_size (le_max_left ..)).trans (le_max_right ..))
    ((Nat.size_le_size (le_max_right ..)).trans (le_max_right ..))

/-- No part of this observation requires a supplied price window. -/
theorem writes_recorded (src : 257 < s) (dest : 257 < dst)
    (sep : Disjoint (rg s (2*l)) (rg dst l)) (input : Ready s dst q m) :
    Recorded denomText m (journal s dst q) := by
  let V := window (max (s+2*l) (dst+l)) (payload q)
  have lay : Layout V s dst l := ⟨src, dest, le_max_left .., le_max_right .., sep⟩
  exact denom_recorded lay input (by simp only [V, window, Window.env]; omega)

theorem Records.word_at (path : Records P x es) (small : ∀ e ∈ es, Small b e)
    (hk : k ≤ es.length) (hy : y ∈ (run P k x).support) (a : ℕ) :
    y.mem a = x.mem a ∨ bits (y.mem a) ≤ b := by
  induction k generalizing y with
  | zero =>
    obtain rfl : y = x := (PMF.mem_support_pure_iff _ _).mp hy
    exact .inl rfl
  | succ k ih =>
    rw [run_add] at hy
    obtain ⟨v, hv, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
    obtain ⟨i, z, _, _, law, mem, _⟩ := path k hk v hv
    rw [law, PMF.mem_support_pure_iff] at hy
    subst y
    have prior := ih (Nat.le_of_succ_le hk) hv
    have good := small _ (List.getElem_mem hk)
    rw [mem]
    cases eq : es[k] with
    | none => exact prior
    | some p =>
      rcases p with ⟨d, w⟩
      rw [eq] at good
      rw [effectMem, Finsupp.update_apply]
      split
      · exact .inr good
      · exact prior

/-- Every actual temporary update, including the signed multiplication and
the intermediate quotient, plus a bound at every supported prefix. -/
theorem temporary_widths (lay : Layout W s dst l) (input : Ready s dst q x.mem)
    (fit : Fits w q) (live : x.halted = false) (here : At P x.pc (code x.pc)) :
    (∀ k (hk : k < (journal s dst q).length), ∀ v ∈ (run P k x).support,
      Fires P v (journal s dst q)[k] ∧ Small (tempBits s dst l w) (journal s dst q)[k]) ∧
    ∀ k ≤ ticks l, ∀ v ∈ (run P k x).support, ∀ a,
      v.mem a = x.mem a ∨ bits (v.mem a) ≤ tempBits s dst l w := by
  have path := writes_recorded lay.srcLow lay.dstLow lay.sep input P x rfl live here
  have small := temp_small s dst fit
  exact ⟨fun k hk v hv => ⟨path k hk v hv, small _ (List.getElem_mem hk)⟩,
    fun _ hk _ hv => path.word_at small (by rw [journal_length]; exact hk) hv⟩

#print axioms tempBits
#print axioms journal_small
#print axioms temporary_widths

end CVPRelease.DenomRAM
