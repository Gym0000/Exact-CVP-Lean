import ExactCVP.ReleaseDenomRAMContract

/-! # Direct memory and canonical rational list interfaces -/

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

open Spec (fractions)
open CVPBase.Distance (clear)

/-- Pairs with strictly positive second words. No reduction condition. -/
def Positive (m : Memory) (s l : ℕ) : Prop :=
  ∀ i : Fin l, 0 < m (s+2*i.val+1)

def readPairs (m : Memory) (s l : ℕ) (pos : Positive m s l) (i : Fin l) : Pair :=
  ⟨m (s+2*i.val), (m (s+2*i.val+1)).toNat, by have := pos i; omega⟩

theorem footprint_subset : footprint dst l ⊆ writes dst l := by
  rw [footprint]
  split
  · exact Finset.Subset.trans
      (show ({20,21,220,256} : Finset ℕ) ⊆ firstWrites by decide) Finset.subset_union_left
  · exact Finset.Subset.refl _

theorem memory_ready (args : Args s dst l m) (pos : Positive m s l) :
    Ready s dst (readPairs m s l pos) m :=
  ⟨args, fun _ => rfl, fun i => (Int.toNat_of_nonneg (pos i).le).symm⟩

theorem memory_fits (pos : Positive m s l) (bound : Edge.RegionFits m s (2*l) w) :
    Fits w (readPairs m s l pos) := by
  intro i
  have den := bound (2*i.val+1) (by omega)
  rw [← Nat.add_assoc] at den
  refine ⟨bound (2*i.val) (by omega), ?_⟩
  change bits (((m (s+2*i.val+1)).toNat : ℕ) : ℤ) ≤ w
  rwa [Int.toNat_of_nonneg (pos i).le]

/-- No logical array needs to be supplied. All factors and signed inputs
in the postcondition are read from the entry memory. -/
theorem from_memory (lay : Layout W s dst l) (args : Args s dst l m)
    (pos : Positive m s l) (bound : Edge.RegionFits m s (2*l) w) (width : l*w ≤ W.width) :
    let D := ∏ i : Fin l, (m (s+2*i.val+1)).toNat
    Runs W denomText m (ticks l) (footprint dst l) (fun u =>
      Args s dst l u ∧ u 220 = (D : ℤ) ∧ 0 < D ∧
      (∀ i : Fin l, u (dst+i.val) = m (s+2*i.val) * ((D : ℤ) / m (s+2*i.val+1))) ∧
      (∀ i : Fin l, (m (s+2*i.val+1)).toNat ∣ D) ∧
      (∀ a ∈ rg s (2*l), u a = m a) ∧
      bits (u 220) ≤ workBits l w ∧ ∀ i : Fin l, bits (u (dst+i.val)) ≤ workBits l w) := by
  intro D
  let q := readPairs m s l pos
  have eq : product q = D := product_eq q
  have fit := memory_fits pos bound
  apply (kernel_run lay (memory_ready args pos) fit width).result
  intro u fr out
  refine ⟨out.input.toArgs, out.result.trans (congrArg Nat.cast eq),
    eq ▸ product_pos q, ?_, fun i => eq ▸ divides q i, ?_, out.bounds fit⟩
  · intro i
    rw [out.table i, scaled, Int.natCast_ediv, ← eq]
    exact congrArg (fun d : ℤ => m (s+2*i.val) * ((product q : ℤ) / d))
      (Int.toNat_of_nonneg (pos i).le)
  · intro a ha
    exact fr.mono footprint_subset a (lay.free (mem_rg.mp ha).1 (mem_rg.mp ha).2)

theorem from_memory_placed (src : 257 < s) (dest : 257 < dst)
    (sep : Disjoint (rg s (2*l)) (rg dst l)) (args : Args s dst l x.mem)
    (pos : Positive x.mem s l) (bound : Edge.RegionFits x.mem s (2*l) w)
    (live : x.halted = false) (here : At P x.pc (code x.pc)) :
    let hi := max (s+2*l) (dst+l)
    ∃ y, Completed (window hi (l*w)) P x y s dst w (readPairs x.mem s l pos) ∧
      y.time ≤ x.time + charge hi (x.pc+30) (l*w) l := by
  obtain ⟨v, h, _, _, _, _, time, _⟩ := kernel_placed src dest sep (memory_ready args pos)
    (memory_fits pos bound) live here
  exact ⟨v, h, time⟩

/-- Flat list reference product. The computation uses no cancellation. -/
def listDen (xs : List ℚ) : ℕ := (xs.map Rat.den).foldr (· * ·) 1

def listPairs (xs : List ℚ) (i : Fin xs.length) : Pair := ofRat (xs.get i)

theorem list_product (xs : List ℚ) : product (listPairs xs) = listDen xs := by
  change (List.ofFn (fun i => (xs.get i).den)).foldr (· * ·) 1 = _
  rw [List.ofFn_comp' xs.get Rat.den, List.ofFn_get]
  rfl

theorem list_table (xs : List ℚ) :
    List.ofFn (scaled (listPairs xs)) = xs.map (clear (listDen xs)) := by
  have eq : scaled (listPairs xs) = fun i => clear (listDen xs) (xs.get i) := by
    funext i
    rw [scaled, list_product]
    rfl
  rw [eq, List.ofFn_comp' xs.get (clear _), List.ofFn_get]

theorem list_ready {xs : List ℚ} (args : Args s dst xs.length m)
    (data : WordsAt m s (fractions xs)) : Ready s dst (listPairs xs) m := by
  have h : WordsAt m s (fractions (List.ofFn xs.get)) := by rwa [List.ofFn_get]
  exact ⟨args, fun i => (Input.vector_pair _ h i).1, fun i => (Input.vector_pair _ h i).2⟩

/-- The exact consecutive table in the same order as the input list. -/
theorem list_run (xs : List ℚ) (lay : Layout W s dst xs.length)
    (args : Args s dst xs.length m) (data : WordsAt m s (fractions xs))
    (fit : ∀ x ∈ xs, bits x.num ≤ w ∧ x.den.size ≤ w) (width : xs.length*w ≤ W.width) :
    Runs W denomText m (ticks xs.length) (footprint dst xs.length)
      (fun u => Args s dst xs.length u ∧ u 220 = (listDen xs : ℤ) ∧
        WordsAt u dst (xs.map (clear (listDen xs))) ∧ WordsAt u s (fractions xs) ∧
        ∀ x ∈ xs, x.den ∣ listDen xs) := by
  have fits : Fits w (listPairs xs) := fun i => fit _ (List.get_mem xs i)
  apply (kernel_run lay (list_ready args data) fits width).result
  intro u fr out
  refine ⟨out.input.toArgs, out.result.trans (congrArg Nat.cast (list_product xs)),
    by rw [← list_table]; exact out.words, ?_, ?_⟩
  · intro i
    have hi := i.isLt.trans_eq (Input.fractions_length xs)
    exact (fr.mono footprint_subset _
      (lay.free (Nat.le_add_right ..) (Nat.add_lt_add_left hi _))).trans (data i)
  · intro z hz
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hz
    rw [← list_product]
    exact divides (listPairs xs) i

#print axioms listDen
#print axioms from_memory
#print axioms from_memory_placed
#print axioms list_run

end CVPRelease.DenomRAM
