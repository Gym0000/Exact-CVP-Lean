import ExactCVP.ReleaseIssuedRun

/-! # The return frame, independent of the guest's success -/

namespace CVPRelease.Issued

open LinftySVP.Algorithm (Memory Program State bits)
open LinftySVP.Algorithm.Structured (SameOutside)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open ShortBits (cap)
open Spec (Basis svpBits)
open MatVec (Mat)
open Simulation (Mark)
open CVPRelease.Flow (Exit)
open QueryRAM (inputBits)

open Guest (Clean Regs)
open QueryRAM (count wireWrites)

variable {m n b q r p w l T : ℕ} {a e : ℤ} {X : Mat m n} {D : Mat n n}
  {Q : Basis m n} {H S : Program} {s : State}
variable {μ : PMF (Exit Mark)} {y : Exit Mark}

/-- Final changes include the copied output and only the committed portion
of the coefficient table. The high journal has been erased at return. -/
def writes (r p m n l committed : ℕ) :=
  (wireWrites r p m n l ∪ changes) ∪
    (rg 0 12 ∪ rg 220 20 ∪ {217,256} ∪ rg (out p l) (1+cap l) ∪ rg (dst p l) committed)

theorem mem_writes {i j : ℕ} : i ∈ writes r p m n l j ↔
    i ∈ wireWrites r p m n l ∨ i ∈ changes ∨ i < 12 ∨ (220 ≤ i ∧ i < 240) ∨
    i = 217 ∨ i = 256 ∨ (out p l ≤ i ∧ i < out p l + 1 + cap l) ∨
    (dst p l ≤ i ∧ i < dst p l + j) := by
  simp only [writes, Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton]
  simp only [Nat.zero_le, true_and, Nat.zero_add, Nat.add_assoc, or_assoc]

theorem Layout.keep (h : Layout b q r p m n) {z z' : Memory} {j : ℕ}
    (fr : SameOutside (writes r p m n l j) z z') :
    (∀ i ∈ rg b (m*n), z' i = z i) ∧ (∀ i ∈ rg q (n*n), z' i = z i) := by
  constructor
  · intro i hi
    have lo := h.leftHigh
    have up := h.leftEnd
    have sep := Finset.disjoint_left.mp h.leftFree hi
    rw [mem_rg] at hi sep
    exact fr _ (by rw [mem_writes, QueryRAM.wire_mem, mem_changes, dst, out]; omega)
  · intro i hi
    have lo := h.rightHigh
    have up := h.rightEnd
    have sep := Finset.disjoint_left.mp h.rightFree hi
    rw [mem_rg] at hi sep
    exact fr _ (by rw [mem_writes, QueryRAM.wire_mem, mem_changes, dst, out]; omega)

theorem encoded_of_same {z z' : Memory} (hr : 257 < r) (hp : 258 ≤ p)
    (stop : r + count m n ≤ p) (enc : QueryRAM.Encoded r p w Q z)
    (fr : ∀ i, 256 < i → i < out p (svpBits Q).length → z' i = z i) :
    QueryRAM.Encoded r p w Q z' := by
  have eq : ∀ i ≤ (svpBits Q).length, z' (p+i) = z (p+i) :=
    fun _ _ => fr _ (by omega) (by unfold out; omega)
  have fields : WordsAt z' r (Spec.basisFields Q) := by
    intro i
    have hi : i.val < count m n := lt_of_lt_of_eq i.isLt (Wire.basisFields_length Q)
    exact (fr _ (by omega) (by unfold out; omega)).trans (enc.output.fields i)
  refine ⟨QueryRAM.Output.ofWords fields enc.output.fits, source_of_same enc.source eq,
    ?_, fun i hi => (eq i hi).trans (enc.loaded i hi), enc.fits⟩
  apply (Tags.stores_congr (m := OutStream.bufferView p z') (u := OutStream.bufferView p z)
    (eq 0 (Nat.zero_le _)) ?_).mpr enc.stores
  intro i hi
  change i < (z p).toNat at hi
  rw [enc.source.header, Int.toNat_natCast] at hi
  exact eq _ (by omega)

/-- Saved rank, table pointer, multiplier, matrix pointer, both input
matrices, the normalized fractions and the entire source including header. -/
structure Retained (b q r p w : ℕ) (a : ℤ) (X : Mat m n) (D : Mat n n)
    (Q : Basis m n) (z : Memory) : Prop where
  rank : z 12 = (n : ℤ)
  table : z 13 = (dst p (svpBits Q).length : ℤ)
  factor : z 16 = a
  matrix : z 17 = (q : ℤ)
  left : Edge.TableAt z b X
  right : Edge.TableAt z q D
  encoded : QueryRAM.Encoded r p w Q z
  regs : Regs (frontier p (svpBits Q).length) 0 z
  clean : Clean (frontier p (svpBits Q).length) z
  suffix : ∀ i, (z 11).toNat ≤ i → i < cap (svpBits Q).length →
    z (dst p (svpBits Q).length+i) = 0

namespace Run
variable (h : Run H S s b q r p e a X D Q T μ)
include h

theorem frame (hy : y ∈ μ.support) :
    SameOutside (writes r p m n (svpBits Q).length (y.state.mem 11).toNat) s.mem y.state.mem := by
  obtain ⟨_,_,_,_,built,call,rfl⟩ := h.linked
  obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  have ret := call.valid z hz
  intro i hi
  simp only [mem_writes, Exit.after] at hi
  by_cases low : i < frontier p (svpBits Q).length
  · have pre := built.frame i (by
      rw [Finset.mem_union]
      exact fun hm => hi (hm.elim Or.inl (fun hc => Or.inr (Or.inl hc))))
    exact (ret.frame i low (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans pre
  · exact (ret.clean i (by omega)).trans
      (h.entry.clean i (by unfold frontier dst out at low; omega)).symm

theorem retained (hy : y ∈ μ.support) :
    Retained b q r p (inputBits e X D) a X D Q y.state.mem := by
  obtain ⟨left,right⟩ := h.layout.keep (h.frame hy)
  have front := h.layout.high
  obtain ⟨u,v,_,_,built,call,rfl⟩ := h.linked
  obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  have ret := call.valid z hz
  obtain ⟨rank,table,suffix⟩ := call.saved hz
  have below (i : ℕ) (lo : 12 ≤ i) (hi : i < out p (svpBits Q).length)
      (skip : i ≠ 217) (own : i < 220 ∨ 240 ≤ i) (ctrl : i ≠ 256) : z.state.mem i = v.mem i :=
    ret.frame i (by unfold frontier dst; omega) lo skip own ctrl (.inl hi)
      (.inl (by unfold dst; omega))
  refine ⟨rank, table,
    (below 16 (by decide) (by unfold out; omega) (by decide) (by decide) (by decide)).trans
      built.desc.factor,
    (below 17 (by decide) (by unfold out; omega) (by decide) (by decide) (by decide)).trans
      built.desc.matrix,
    fun i j => (left _ (Edge.row_mem b i j)).trans (h.entry.input.left i j),
    fun i j => (right _ (Edge.row_mem q i j)).trans (h.entry.input.right i j),
    encoded_of_same h.layout.fieldHigh front h.layout.fieldEnd built.encoded ?_,
    ret.regs, ret.clean, ?_⟩
  · intro i lo hi
    exact (below i (by omega) hi (by omega) (by omega) (by omega)).trans
      (setup_frame built.prolog.frame i (by omega))
  · intro i lo hi
    exact (suffix i lo hi).trans (built.tailClean _ (by unfold dst; omega))

/-- An accepted option supplies precisely the matrix and vector payload
expected by MatVec, with a common bound also covering the saved factor. -/
theorem matVec (hy : y ∈ μ.support) {x : Spec.Coeff n}
    (ok : Decode.observe n (dst p (svpBits Q).length) y.state.mem = some x) :
    let w := max (bits a) (max (inputBits e X D) (cap (svpBits Q).length))
    MatVec.Inputs q (dst p (svpBits Q).length) w D x y.state.mem ∧
      y.state.mem 2 = 1 ∧ bits (y.state.mem 16) ≤ w := by
  intro w
  have kept := h.retained hy
  unfold Decode.observe at ok
  split at ok
  · rename_i yes
    obtain rfl := Option.some.inj ok
    have widths : ∀ i : Fin n,
        bits (y.state.mem (dst p (svpBits Q).length+i.val)) < cap (svpBits Q).length := by
      obtain ⟨_,_,_,_,_,call,rfl⟩ := h.linked
      obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
      exact (call.accepted hz yes).2.2.2.2
    refine ⟨⟨kept.right, fun _ => rfl, fun i j => ?_, fun i => ?_⟩, yes, ?_⟩
    · exact ((QueryRAM.inputBounds h.positive X D).right i j).trans
        ((le_max_left ..).trans (le_max_right ..))
    · exact (widths i).le.trans ((le_max_right ..).trans (le_max_right ..))
    · rw [kept.factor]
      exact le_max_left ..
  · contradiction

end Run

#print axioms Run.frame
#print axioms Run.retained
#print axioms Run.matVec

end CVPRelease.Issued
