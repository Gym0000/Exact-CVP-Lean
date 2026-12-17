import ExactCVP.ReleaseLeafBatch
import ExactCVP.ReleaseSeriesRows
import ExactCVP.ReleaseSplitPaths
import ExactCVP.ReleaseEndLeaf
import ExactCVP.ReleaseFrontEncoding

/-! # The row array at the free cursor

The output base is a genuine address even when the stride or the count is
zero. Only the return header, the one register and the product are written.
-/

namespace CVPRelease.ZeroMarks

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LeafBatch (Row Header)
open CVPRelease.Flow (Segment Exit)
open CVP.BinaryFiber
open Guest (Clean)

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {m v : Memory} {F n u N j : ℕ} {W : Window}

/-- The three arguments used after the branch has been selected. -/
structure Args (F n u : ℕ) (m : Memory) : Prop where
  rank : m 225 = (n : ℤ)
  base : m 227 = (F : ℤ)
  count : m 230 = (u : ℤ)

/-- The only additional input at the test is the actual child count. -/
structure Input (N F n u : ℕ) (m : Memory) : Prop extends Args F n u m where
  children : m 221 = (N : ℤ)

def zeros (n u : ℕ) : List (Row n) := List.replicate u 0

def stop (F n u : ℕ) := F + u*n

/-- An interface shared by the empty producer and the positive producer. -/
structure Rows (F n u : ℕ) (xs : List (Row n)) (m : Memory) : Prop where
  header : Header F u n m
  cursor : m 219 = (stop F n u : ℤ)
  length : xs.length = u
  data : WordsAt m F (xs.flatMap vw)
  clean : Clean (stop F n u) m

variable {xs : List (Row n)}

theorem Rows.read (a : Rows F n u xs m) : LeafBatch.read n m = xs :=
  a.header.read a.length a.data

theorem Rows.flat (a : Rows F n u xs m) : LeafBatch.flat m = xs.flatMap vw :=
  a.header.flat a.length a.data

theorem Rows.get (a : Rows F n u xs m) (i : Fin xs.length) (l : Fin n) :
    m (F+i.val*n+l.val) = xs.get i l :=
  CenterRAM.coord_fields.mp ((PickRow.records_iff F xs).mp a.data i) l

theorem zeros_length (n u : ℕ) : (zeros n u).length = u := List.length_replicate ..

theorem zeros_words (zero : ∀ i < u*n, m (F+i) = 0) :
    WordsAt m F ((zeros n u).flatMap vw) := by
  apply (PickRow.records_iff F (zeros n u)).mpr
  intro i
  apply CenterRAM.coord_fields.mpr
  intro l
  have bound : i.val < u := by simpa only [zeros_length] using i.isLt
  have room := Nat.mul_le_mul_right n bound
  rw [Nat.succ_mul] at room
  rw [PickRow.rowBase,Nat.add_assoc,zero _ (by omega)]
  have h : (zeros n u).get i = 0 := (List.mem_replicate.mp (List.get_mem (zeros n u) i)).2
  rw [h]; rfl

theorem Rows.keep (a : Rows F n u xs m) (hi : 256 < F)
    (fr : ∀ i, i = 100 ∨ i = 102 ∨ i = 248 ∨ i = 219 ∨ 256 < i → v i = m i) :
    Rows F n u xs v :=
  ⟨⟨(fr 100 (by omega)).trans a.header.count,(fr 102 (by omega)).trans a.header.ptr,
     (fr 248 (by omega)).trans a.header.rank⟩,
   (fr 219 (by omega)).trans a.cursor,a.length,fun l => (fr _ (by omega)).trans (a.data l),
   fun i h => (fr i (by unfold stop at h; omega)).trans (a.clean i h)⟩

/-- Register 101 holds the flat length, including at rank zero. -/
def reserveOps : Ops :=
  [.const r[103] 1, .mul r[100] r[230] r[103], .mul r[102] r[227] r[103],
   .mul r[248] r[225] r[103], .mul r[101] r[100] r[248], .add r[219] r[102] r[101]]

def reserve : Text := block reserveOps

def registers : Finset ℕ := {100,101,102,103,248,219}

def window (F n u : ℕ) : Window := ⟨258, stop F n u + n + u, 0, Nat.le_refl _⟩

theorem reserve_size : (lowered reserve).size = 6 := rfl
theorem reserve_clean : coinFree (lowered reserve) = true := rfl

theorem reg_low {l : ℕ} (a : l ∈ registers) : l < 256 := by
  simp only [registers,Finset.mem_insert,Finset.mem_singleton] at a
  omega

structure Prepared (F n u : ℕ) (m : Memory) : Prop where
  header : Header F u n m
  cursor : m 219 = (stop F n u : ℤ)
  one : m 103 = 1
  left : m 101 = ((u*n : ℕ) : ℤ)

/-- The reservation is safe even if no part of high memory is initialized. -/
theorem prepare_exact (hi : 256 < F) (a : Args F n u m) :
    ∃ v, Edge.ExactRun (window F n u) reserve m v 6 registers ∧ Prepared F n u v ∧
      Edge.Observed reserve m (List.replicate 6 none) := by
  let w := window F n u
  have top : w.hi = F+u*n+n+u := rfl
  have word (i : ℕ) (h : i ≤ w.hi) : addressBits i ≤ (w.env 0).width := address_word h
  have hf := word F (by omega)
  have hn := word n (by omega)
  have hu := word u (by omega)
  have ho : 1 ≤ (w.env 0).width := word 1 (by omega)
  have hw : bits ((u : ℤ)*n) ≤ (w.env 0).width := by
    rw [← Nat.cast_mul]
    exact word (u*n) (by omega)
  have safe : safeBlock w reserveOps m := by
    simp [reserveOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,memoryAddresses,
      operands,Finsupp.update_apply,a.rank,a.base,a.count]
    omega
  have wr : writesIn registers reserveOps m := by
    simp [registers,reserveOps,writesIn,Named.Op.lower,writeAddress]
  refine ⟨_,Edge.ExactRun.ofBlock reserveOps safe wr,⟨⟨?_,?_,?_⟩,?_,?_,?_⟩,
    Edge.Observed.ops reserveOps (by simp [reserveOps,Named.Op.lower]) rfl⟩
  all_goals simp [reserveOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,
    a.rank,a.base,a.count,stop]

theorem reserve_exact (hi : 256 < F) (a : Args F n u m) (fresh : Clean F m) :
    ∃ v, Edge.ExactRun (window F n u) reserve m v 6 registers ∧
      Rows F n u (zeros n u) v ∧ Edge.Observed reserve m (List.replicate 6 none) := by
  obtain ⟨v,e,h,obs⟩ := prepare_exact hi a
  have zero : Clean F v := by
    intro l hl
    exact (e.frame l (fun z => by have := reg_low z; omega)).trans (fresh l hl)
  exact ⟨v,e,⟨h.header,h.cursor,zeros_length ..,zeros_words (fun i _ => zero _ (by omega)),
    fun i b => zero i (by unfold stop at b; omega)⟩,obs⟩

theorem reserve_runs (hi : 256 < F) (a : Args F n u m) (fresh : Clean F m) :
    Runs (window F n u) reserve m 6 registers (Rows F n u (zeros n u)) := by
  obtain ⟨_,e,out,_⟩ := reserve_exact hi a fresh
  exact e.runs out

#print axioms reserve
#print axioms window
#print axioms reserve_exact
#print axioms reserve_runs

end CVPRelease.ZeroMarks
