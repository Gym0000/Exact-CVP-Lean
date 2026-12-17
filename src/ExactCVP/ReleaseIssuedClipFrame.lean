import ExactCVP.ReleaseIssuedClipRun

/-! # Preservation, including the parsed reply and the caller's clean frontier -/

namespace CVPRelease.IssuedClip

open LinftySVP.Algorithm (Memory Program State run WellFormed)
open LinftySVP.Algorithm.Structured (SameOutside)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff svpBits)
open MatVec (Mat)
open NetTape (Call)
open QueryRAM (inputBits)
open Issued (dst frontier read)
open CVPRelease.Flow (Exit)
open Simulation (Mark)

variable {m n b q r p z o u w T k l : ℕ} {e : ℤ} {X : Mat m n} {A : Basis m n}
  {H S : Program} {s : State} {μ : PMF (Exit Mark)} {ν : PMF (Exit (Coeff n))}
  {y : Exit Mark} {v : Exit (Coeff n)} {c : Call m n} {a t : Memory}

theorem mem_writes {i : ℕ} : i ∈ writes z o m n ↔
    (20 ≤ i ∧ i < 30) ∨ i = 200 ∨ i = 202 ∨ (210 ≤ i ∧ i ≤ 218) ∨
    (220 ≤ i ∧ i ≤ 222) ∨ i = 226 ∨ i = 227 ∨ (230 ≤ i ∧ i ≤ 232) ∨ i = 256 ∨
    (z ≤ i ∧ i < z+m) ∨ (o ≤ i ∧ i < o+n) := by
  simp only [writes, ClipRAM.finishWrites, ClipRAM.afterWrites, ClipRAM.switchWrites,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_copies,
    MatVec.mem_writes, ClipRAM.mem_writes]
  omega

namespace Layout
variable (lay : Layout b q r p z o m n) (fr : SameOutside (writes z o m n) a t)
include lay fr

theorem registers (i : ℕ) (hi : i < 20 ∨ 240 ≤ i ∧ i < 256) : t i = a i := by
  have := lay.zeroHigh
  have := lay.outputHigh
  exact fr _ (by rw [mem_writes]; omega)

omit lay in
theorem high_eq (i : ℕ) (hi : 256 < i) (hz : i ∉ rg z m) (ho : i ∉ rg o n) :
    t i = a i := by
  rw [mem_rg] at hz ho
  exact fr _ (by rw [mem_writes]; omega)

theorem above (i : ℕ) (hi : p ≤ i) : t i = a i := by
  have := lay.toLayout.high
  have := lay.zeroEnd
  have := lay.outputEnd
  exact fr _ (by rw [mem_writes]; omega)

theorem tables :
    (∀ i ∈ rg b (m*n), t i = a i) ∧ (∀ i ∈ rg q (n*n), t i = a i) ∧
    (∀ i ∈ rg r (QueryRAM.count m n), t i = a i) := by
  refine ⟨fun i hi => high_eq fr i (lay.leftHigh.trans_le (mem_rg.mp hi).1)
      (Finset.disjoint_left.mp lay.leftZero hi) (Finset.disjoint_left.mp lay.leftOutput hi),
    fun i hi => high_eq fr i (lay.rightHigh.trans_le (mem_rg.mp hi).1)
      (Finset.disjoint_left.mp lay.rightZero hi) (Finset.disjoint_left.mp lay.rightOutput hi),
    fun i hi => high_eq fr i ?_ (Finset.disjoint_left.mp lay.fieldZero hi)
      (Finset.disjoint_left.mp lay.fieldOutput hi)⟩
  have := lay.fieldHigh
  have := (mem_rg.mp hi).1
  omega

theorem clean (old : Guest.Clean (frontier p l) a) : Guest.Clean (frontier p l) t := by
  intro i hi
  exact (lay.above fr i ((before_table p l).trans
    ((Nat.le_add_right ..).trans hi))).trans (old i hi)

theorem reply (ptr : a 13 = (dst p l : ℤ)) : read n t = read n a := by
  rw [Issued.read,Issued.read,lay.registers fr 13 (by decide),ptr,Int.toNat_natCast,Decode.observe,
    Decode.observe,lay.registers fr 2 (by decide)]
  split
  · exact congrArg some (funext fun i => lay.above fr _ ((before_table p l).trans
      (Nat.le_add_right ..)))
  · rfl

end Layout

/-- The complete return frame uses the committed prefix, even for a bad
reply. The parse count is unchanged by all three subsequent phases. -/
def changes (r p z o m n l j : ℕ) := Issued.writes r p m n l j ∪ writes z o m n

/-- Every named fact below concerns the same final memory. -/
structure Result (b q p z o u : ℕ) (e : ℤ) (X : Mat m n) (A : Basis m n)
    (c : Call m n) (s t : Memory) : Prop where
  caller : ∀ i, 240 ≤ i → i < 256 → t i = s i
  left : ∀ i ∈ rg b (m*n), t i = s i
  right : ∀ i ∈ rg q (n*n), t i = s i
  clean : Guest.Clean (frontier p (length c)) t
  rank : t 12 = (n : ℤ)
  table : t 13 = (dst p (length c) : ℤ)
  multiplier : t 16 = c.multiplier
  matrix : t 17 = (q : ℤ)
  change : Edge.TableAt t q c.change
  finished : ClipRAM.Finished q (dst p (length c)) b z o u (payloadWidth e X c)
    e A X ((NetTape.Plan.ask c).finish (read n t)) t

namespace Run
variable (h : Run H S s b q r p z o u e X A c T μ ν)
include h

/-- The caller bank and both input tables survive at *every* prefix of
the continuation, not only at its live return. -/
theorem prefix_frame (hy : y ∈ μ.support) (visit : Visit H b q p z o u e X A c y v)
    {i : ℕ} {x : State} (hi : i ≤ v.ticks-y.ticks) (hx : x ∈ (run H i y.state).support) :
    SameOutside (writes z o m n) y.state.mem x.mem ∧
    (∀ j, 240 ≤ j → j < 256 → x.mem j = s.mem j) ∧
    (∀ j ∈ rg b (m*n), x.mem j = s.mem j) ∧
    (∀ j ∈ rg q (n*n), x.mem j = s.mem j) ∧
    (∀ j ∈ rg r (QueryRAM.count m n), x.mem j = y.state.mem j) ∧
    (∀ j ≥ p, x.mem j = y.state.mem j) ∧ Guest.Clean (frontier p (length c)) x.mem := by
  obtain ⟨k,eq,path⟩ := visit.path
  have fr := path.paid.frame_at (show i ≤ k by omega) hx
  obtain ⟨left,right,fields⟩ := h.layout.tables fr
  obtain ⟨first,second⟩ := h.issued.layout.keep (h.issued.frame hy)
  exact ⟨fr,fun j lo up => (h.layout.registers fr j (.inr ⟨lo,up⟩)).trans (saved h.issued hy j lo up),
    fun j hj => (left j hj).trans (first j hj),fun j hj => (right j hj).trans (second j hj),
    fields,h.layout.above fr,h.layout.clean fr (h.issued.retained hy).clean⟩

theorem reply_eq (hy : y ∈ μ.support) (visit : Visit H b q p z o u e X A c y v) :
    read n v.state.mem = read n y.state.mem := by
  obtain ⟨_,_,path⟩ := visit.path
  exact h.layout.reply path.paid.frame (h.issued.retained hy).table

theorem frame (hv : v ∈ ν.support) :
    SameOutside (changes r p z o m n (length c) (v.state.mem 11).toNat) s.mem v.state.mem := by
  obtain ⟨y,hy,visit⟩ := h.visit hv
  obtain ⟨_,_,path⟩ := visit.path
  rw [h.layout.registers path.paid.frame 11 (by decide)]
  exact (h.issued.frame hy).union_trans path.paid.frame

theorem result (hv : v ∈ ν.support) :
    Result b q p z o u e X A c s.mem v.state.mem ∧
    v.value = output n v.state.mem ∧ v.value = value A u c (read n v.state.mem) ∧
    Edge.RowAt v.state.mem o v.value := by
  obtain ⟨y,hy,visit⟩ := h.visit hv
  obtain ⟨k,eq,path⟩ := visit.path
  obtain ⟨fr,bank,left,right,_,_,clean⟩ := h.prefix_frame hy visit (by omega : k ≤ v.ticks-y.ticks)
    path.paid.member
  have keep := h.issued.retained hy
  have reg := h.layout.registers fr
  have out := path.result
  rw [← h.reply_eq hy visit] at out
  have answer := visit.answer.trans (congrArg (value A u c) (h.reply_eq hy visit).symm)
  refine ⟨⟨bank,left,right,clean,(reg 12 (by decide)).trans keep.rank,
    (reg 13 (by decide)).trans keep.table,(reg 16 (by decide)).trans keep.factor,
    (reg 17 (by decide)).trans keep.matrix,?_,out⟩,visit.resident,answer,?_⟩
  · exact fun i j => (right _ (Edge.row_mem q i j)).trans (h.issued.entry.input.right i j)
  · rw [answer]
    exact out.output

theorem jointLaw :
    ν.map (fun v => (read n v.state.mem,output n v.state.mem)) =
      (Decode.kernel S (svpBits c.query) T n).map (fun reply => (reply,value A u c reply)) := by
  rw [← h.issued.registerLaw.2,PMF.map_comp,PMF.map_comp]
  obtain ⟨g,hg,valid⟩ := h.coupled
  rw [hg,PMF.map_comp]
  apply Flow.map_on
  intro y hy
  have visit := valid y hy
  exact Prod.ext (h.reply_eq hy visit) (visit.resident.symm.trans visit.answer)

end Run

end CVPRelease.IssuedClip
