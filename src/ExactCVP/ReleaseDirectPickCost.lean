import ExactCVP.ReleaseDirectPickRun

/-! # Pricing by the three resident arrays

Only one factor in the price is linear in the occurrence count. The other
uses bit lengths, including those of the count, frontier and entry PC.
-/

namespace CVPRelease.DirectPick

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_length fragment_seq)
open RSA.Machine.Primitives (coinFree)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Edge (Fits TableAt RowAt ExactRun)
open ScoreRAM (clearedX clearedV)

variable {m n u w : ℕ} {d : Site} {W : Window} {s v z : Memory}
  {A : Basis m n} {t : Fin m → ℚ} {xs : List (Coeff n)}

abbrev FitsInput (w : ℕ) (A : Basis m n) (t : Fin m → ℚ) (xs : List (Coeff n)) :=
  Represent.Fits w (clearedX A t) (clearedV A t) xs

noncomputable def dataWidth (d : Site) (m n u : ℕ) (s : Memory) :=
  (rg d.matrix (m*n) ∪ rg d.target m ∪ rg d.rows (u*n)).sup fun i => bits (s i)

theorem Input.fits (h : Input d A t xs s) : FitsInput (dataWidth d m n xs.length s) A t xs := by
  have le {a : ℕ} (mem : a ∈ rg d.matrix (m*n) ∪ rg d.target m ∪ rg d.rows (xs.length*n)) :
      bits (s a) ≤ dataWidth d m n xs.length s :=
    Finset.le_sup (f:=fun j => bits (s j)) mem
  constructor
  · intro i j
    rw [← h.matrix i j]
    exact le (Finset.mem_union_left _ (Finset.mem_union_left _ (Edge.row_mem d.matrix i j)))
  · intro i
    rw [← h.target i]
    exact le (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_rg.mpr (by omega))))
  · intro i j
    rw [← h.rows i j]
    exact le (Finset.mem_union_right _ (Edge.row_mem d.rows i j))

theorem row_fit (f : FitsInput w A t xs) : ∀ x ∈ xs, Fits w x := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
  exact f.rows i

def width (w u : ℕ) := w+2+u.size
def window (d : Site) (u m n w : ℕ) :=
  ScoreRAM.window (finish d u n) (width w u) m n

theorem pair_signed (b : Bounds d m n xs.length)
    (ready : SparsePairs.Resident (bases d xs.length n) A t xs [0] 0 v)
    (fit : FitsInput w A t xs) :
    ∃ z, ExactRun (window d xs.length m n w) SparsePairs.searchText v z
      (SparsePairs.searchTicks xs.length m n)
      (SparsePairs.searchWrites (bases d xs.length n) xs.length n) := by
  have lay : SparsePairs.Layout (window d xs.length m n w) (bases d xs.length n)
      m n xs.length ([0] : List (Coeff n)).length := b.layout le_rfl
  have hw : SparsePairs.pairWidth w xs.length 1 ≤ width w xs.length := by
    unfold SparsePairs.pairWidth width
    rw [show (1:ℕ).size = 1 by decide]
    omega
  have le : w ≤ width w xs.length := by unfold width; omega
  have signed : SparsePairs.Bounds w (width w xs.length) (clearedX A t) (clearedV A t)
      xs.get ([0] : List (Coeff n)).get 0 := by
    refine ⟨fit.rows,fun i => singleton_fit _ (List.get_mem ..),zero_fit,
      fun i j => (fit.matrix i j).trans le,fun i => (fit.target i).trans le,hw⟩
  obtain ⟨z,path,_⟩ := SparsePairs.search_exact lay ready signed (ScoreRAM.window_fits ..)
  refine ⟨z,?_⟩
  simpa only [List.length_singleton,Nat.mul_one] using path

/-- This second certificate for the same fixed text uses no rational
encoding length or bound on the values of unused memory. -/
theorem signed_path (h : Input d A t xs s) (f : FitsInput w A t xs) :
    ∃ z, ExactRun (window d xs.length m n w) text s z (ticks xs.length m n)
      (writes d xs.length n) := by
  have room : finish d xs.length n ≤ (window d xs.length m n w).hi := le_rfl
  obtain ⟨v,setupPath,ready,_⟩ := prepare h room
  obtain ⟨z,path⟩ := pair_signed h.bounds ready f
  exact ⟨z,(setupPath.enlarge (F:=writes d xs.length n) Finset.subset_union_left).seq
    (path.enlarge Finset.subset_union_right)⟩

def tickBound (u m n : ℕ) := (u+1)*(80*(m+1)*(n+1))
def address (d : Site) (u n pc : ℕ) := d.free.size + u.size + n.size + pc.size + 9
def word (d : Site) (u m n w pc : ℕ) :=
  4*width w u + 2*n.size + m.size + address d u n pc + 5
def unit (d : Site) (u m n w pc : ℕ) :=
  1 + 3*address d u n pc + (word d u m n w pc + 1)^2
def price (d : Site) (u m n w pc : ℕ) :=
  (u+1)*(80*(m+1)*(n+1)*unit d u m n w pc)

theorem rate (u m n : ℕ) : ticks u m n ≤ tickBound u m n := by
  apply (Nat.add_le_add_left (SparsePairs.search_rate u m n) 16).trans
  unfold tickBound
  have pos : 1 ≤ (u+1)*(m+1)*(n+1) := Nat.succ_le_of_lt (by positivity)
  calc
    _ ≤ 16*((u+1)*(m+1)*(n+1)) + 64*((u+1)*(m+1)*(n+1)) := by omega
    _ = _ := by ring

private theorem add_bits (x y : ℕ) : (x+y).size ≤ max x.size y.size + 1 := by
  rw [Nat.size_le,pow_succ]
  have := Nat.size_le.mp (le_max_left x.size y.size)
  have := Nat.size_le.mp (le_max_right x.size y.size)
  omega

theorem growth (d : Site) (u n : ℕ) :
    finish d u n = d.free + (u*n+u+2*n) ∧
    (finish d u n).size ≤ d.free.size + u.size + n.size + 4 := by
  unfold finish
  have prod : (u*n).size ≤ u.size+n.size := by
    rw [Nat.size_le,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)
  have := add_bits d.free n
  have := add_bits (d.free+n) (u*n)
  have := add_bits (d.free+n+u*n) u
  have := add_bits (d.free+n+u*n+u) n
  omega

theorem address_le (d : Site) (u n pc : ℕ) :
    (max (finish d u n) (pc+145)).size ≤ address d u n pc := by
  have := (growth d u n).2
  have last := add_bits pc 145
  rw [show (145:ℕ).size = 8 by decide] at last
  unfold address
  rcases max_choice (finish d u n) (pc+145) with e|e <;> rw [e] <;> omega

theorem unit_le (d : Site) (u m n w pc : ℕ) :
    ScoreRAM.tickPrice (finish d u n) (pc+145) (width w u) m n ≤ unit d u m n w pc := by
  have := address_le d u n pc
  unfold ScoreRAM.tickPrice ScoreRAM.wordBound unit word
  gcongr

theorem charge_le (d : Site) (u m n w pc : ℕ) :
    ScoreRAM.tickPrice (finish d u n) (pc+145) (width w u) m n * tickBound u m n ≤
      price d u m n w pc := by
  apply (Nat.mul_le_mul_right _ (unit_le d u m n w pc)).trans
  unfold price tickBound
  exact le_of_eq (by ring)

theorem price_mono {u' w' : ℕ} (d : Site) (m n pc : ℕ) (hu : u ≤ u') (hw : w ≤ w') :
    price d u m n w pc ≤ price d u' m n w' pc := by
  have := Nat.size_le_size hu
  unfold price unit word width address
  gcongr

#print axioms Input.fits
#print axioms signed_path
#print axioms rate
#print axioms growth
#print axioms charge_le
#print axioms price_mono

end CVPRelease.DirectPick
