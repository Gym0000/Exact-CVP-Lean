import ExactCVP.ReleaseIssuedAsk
import ExactCVP.ReleaseIssuedText

/-! # Reading the physical return using the saved descriptors -/

namespace CVPRelease.Issued

open LinftySVP.Algorithm (Memory Program State bits)
open RSA.RAM.Lib (WordsAt)
open Spec (Basis Coeff svpBits)
open MatVec (Mat)
open Simulation (Mark)
open CVPRelease.Flow (Exit Segment)
open QueryRAM (inputBits)
open ShortBits (cap)

variable {m n b q r p T : ℕ} {a e : ℤ} {X : Mat m n} {D : Mat n n}
  {Q : Basis m n} {H S : Program} {s : State}
variable {μ : PMF (Exit Mark)} {y : Exit Mark}

/-- A view of a return using register 13, with no wire address or length. -/
def read (n : ℕ) (z : Memory) : Option (Coeff n) := Decode.observe n (z 13).toNat z

def readExit (n : ℕ) (y : Exit Mark) : Exit (Option (Coeff n)) :=
  ⟨read n y.state.mem,y.state,y.ticks⟩

/-- Read the change of basis through the saved matrix pointer. -/
def change (n : ℕ) (z : Memory) : Mat n n :=
  Matrix.of (Edge.tableView z (z 17).toNat n n)

namespace Run
variable (h : Run H S s b q r p e a X D Q T μ)
include h

theorem read_eq (hy : y ∈ μ.support) :
    read n y.state.mem = Decode.observe n (dst p (svpBits Q).length) y.state.mem := by
  rw [read,(h.retained hy).table,Int.toNat_natCast]

theorem projection :
    μ.map (readExit n) = μ.map (Decode.readExit n (dst p (svpBits Q).length)) := by
  rw [PMF.map, PMF.map]
  apply CVPRelease.Flow.bind_on
  intro y hy
  simp only [Function.comp_apply,readExit,Decode.readExit,h.read_eq hy]

/-- The value paired with the physical exit is read from registers 2
and 13 and the integer array itself. Resumption keeps the true elapsed count. -/
theorem registerLaw :
    Segment H s (ticks m n (inputBits e X D) (svpBits Q).length T) (μ.map (readExit n)) ∧
      (μ.map (readExit n)).map Exit.value = Decode.kernel S (svpBits Q) T n := by
  rw [h.projection]
  exact h.optional

theorem registers (hy : y ∈ μ.support) :
    let z := y.state.mem
    let l := (svpBits Q).length
    z 12 = (n : ℤ) ∧ z 13 = (dst p l : ℤ) ∧ z 14 = (l : ℤ) ∧ z 15 = (cap l : ℤ) ∧
    z 16 = a ∧ z 17 = (q : ℤ) ∧ z 204 = (p : ℤ) ∧ z 216 = (out p l : ℤ) ∧
    z 220 = (frontier p l : ℤ) ∧ change n z = D ∧
    WordsAt z b (Spec.rows X) ∧ WordsAt z (z 17).toNat (Spec.rows D) ∧
    read n z = Decode.reply n (cap l) y.value.guest.mem := by
  intro z l
  have kept := h.retained hy
  have hi := h.layout.high
  have lo := h.layout.fieldHigh
  have extras : z 14 = (l : ℤ) ∧ z 15 = (cap l : ℤ) ∧ z 216 = (out p l : ℤ) := by
    obtain ⟨_,v,_,_,built,call,rfl⟩ := h.linked
    obtain ⟨t,ht,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    have same (i : ℕ) (left : 12 ≤ i) (right : i ≤ 216) : t.state.mem i = v.mem i :=
      (call.valid t ht).frame i (by unfold frontier dst out; omega)
        left (by omega) (by omega) (by omega) (.inl (by unfold out; omega))
        (.inl (by unfold dst out; omega))
    exact ⟨(same 14 (by decide) (by decide)).trans built.desc.len,
      (same 15 (by decide) (by decide)).trans built.desc.capacity,
      (same 216 (by decide) le_rfl).trans built.desc.copy⟩
  refine ⟨kept.rank,kept.table,extras.1,extras.2.1,
    kept.factor,kept.matrix,?_,extras.2.2,kept.regs.1,?_,
    Edge.tableAt_iff_words.mp kept.left,?_,(h.read_eq hy).trans (h.observed hy).1⟩
  · exact (h.frame hy 204 (by rw [mem_writes,QueryRAM.wire_mem,mem_changes,dst,out]; omega)).trans
      h.entry.dest
  · unfold change z
    rw [kept.matrix,Int.toNat_natCast]
    ext i j
    exact kept.right i j
  · unfold z
    rw [kept.matrix,Int.toNat_natCast]
    exact Edge.tableAt_iff_words.mp kept.right

/-- No vector assumption is made. When the read succeeds, the saved
pointers index both physical inputs of the next matrix-vector routine. -/
theorem payload (hy : y ∈ μ.support) {x : Coeff n} (yes : read n y.state.mem = some x) :
    let z := y.state.mem
    let w := max (bits a) (max (inputBits e X D) (cap (svpBits Q).length))
    z 2 = 1 ∧ z 11 = (n : ℤ) ∧ z 16 = a ∧ bits (z 16) ≤ w ∧
    MatVec.Inputs (z 17).toNat (z 13).toNat w D x z ∧
    WordsAt z (z 13).toNat (List.ofFn x) := by
  rw [h.read_eq hy] at yes
  obtain ⟨inp,ok,bound⟩ := h.matVec hy yes
  have kept := h.retained hy
  have count : y.state.mem 11 = (n : ℤ) := by
    obtain ⟨_,_,_,_,_,call,rfl⟩ := h.linked
    obtain ⟨t,ht,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact (call.accepted ht ok).2.2.1
  dsimp only
  rw [kept.matrix,kept.table,Int.toNat_natCast,Int.toNat_natCast]
  exact ⟨ok,count,kept.factor,bound,inp,Edge.rowAt_iff_words.mp inp.vec⟩

end Run

#print axioms Run.registerLaw
#print axioms Run.registers
#print axioms Run.payload

end CVPRelease.Issued
