import ExactCVP.ReleaseOtherRowsScalar

/-! # Two signed loads, arithmetic and one store per coordinate -/

namespace CVPRelease.OtherRows

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)
open LabelMaterial (Buffer)

namespace Pass

open Chunks (indirect blockLog)
open LinftySVP.Algorithm.Structured.Op (instruction eval)
open Edge (Observed Log)

def temps : Finset ℕ := {235,236,237,238,256}

def writes (q d : ℕ) := temps ∪ rg q d

variable {W : Window} {s z : Memory} {w d x y q k : ℕ} {p : Pass} {a b : Fin d → ℤ}

/-- The left source can be overwritten in place. Only unread coordinates
must be separate from the current store. -/
structure Layout (W : Window) (x y q d : ℕ) : Prop where
  left : Buffer W x d
  right : Buffer W y d
  dest : Buffer W q d
  unread : ∀ i j : Fin d, i.val < j.val → x+i.val ≠ q+j.val
  free : Disjoint (rg y d) (rg q d)

structure Pointers (p : Pass) (x y q : ℕ) (s : Memory) : Prop where
  one : s 231 = 1
  left : s p.left.val = (x : ℤ)
  right : s p.right.val = (y : ℤ)
  dest : s p.dest.val = (q : ℤ)

theorem Pointers.keep (r : Pointers p x y q s) (eq : ∀ i < 235, z i = s i) :
    Pointers p x y q z :=
  ⟨(eq _ (by decide)).trans r.one,
    (eq _ (by cases p <;> decide)).trans r.left,
    (eq _ (by cases p <;> decide)).trans r.right,
    (eq _ (by cases p <;> decide)).trans r.dest⟩

theorem not_temp {i : ℕ} (hi : 256 < i) : i ∉ temps := by
  simp only [temps, Finset.mem_insert, Finset.mem_singleton]
  omega

def columnLog (p : Pass) (x y q : ℕ) (a b : Fin d → ℤ) (j : Fin d) : Log :=
  [none, none, some (.read (x+j.val) (a j)), none, some (.read (y+j.val) (b j)),
   none, none, none, some (.write (q+j.val) (p.value (a j) (b j)))]

theorem read_log (r base : Fin 256) {u : ℤ} (reg : s base.val = (x : ℤ))
    (count : s 238 = (k : ℤ)) (lo : 256 < x+k) (word : s (x+k) = u) :
    Observed (block (LabelMaterial.fetch r base 238)) s [none, some (.read (x+k) u)] := by
  apply Observed.ops _ (by simp [LabelMaterial.fetch, Named.Op.lower])
  have eff : ((x : ℤ)+k).toNat = x+k := by omega
  have ne : x+k ≠ r.val := by omega
  simp [LabelMaterial.fetch, blockLog, Named.Op.lower, instruction, eval, indirect,
    Finsupp.update_apply, reg, count, eff, ne, word]

theorem write_log {u : ℤ} (reg : s p.dest.val = (q : ℤ)) (count : s 238 = (k : ℤ))
    (word : s 235 = u) :
    Observed (block p.store) s [none, some (.write (q+k) u)] := by
  apply Observed.ops _ (by simp [store, Named.Op.lower])
  have eff : ((q : ℤ)+k).toNat = q+k := by omega
  simp [store, blockLog, Named.Op.lower, instruction, eval, indirect,
    Finsupp.update_apply, reg, count, eff, word]

/-- The precise single-cell frame is needed to retain both the unread
prefix of the image and the already corrected suffix. -/
theorem column_exact (j : Fin d) (l : Layout W x y q d) (r : Pointers p x y q s)
    (cnt : s 238 = ((j.val+1 : ℕ) : ℤ)) (xs : s (x+j.val) = a j) (ys : s (y+j.val) = b j)
    (ha : bits (a j) ≤ w) (hb : bits (b j) ≤ w) (wide : w+2 ≤ (W.env 0).width) :
    ∃ z, ExactRun W p.column s z 9 (insert (q+j.val) temps) ∧
      z 238 = (j.val : ℤ) ∧ z (q+j.val) = p.value (a j) (b j) ∧
      Observed p.column s (p.columnLog x y q a b j) := by
  have room := l.dest.room
  obtain ⟨lx,hx⟩ := l.left.slot j
  obtain ⟨ly,hy⟩ := l.right.slot j
  obtain ⟨lq,hq⟩ := l.dest.slot j
  obtain ⟨t, dec, pos⟩ := LabelMaterial.down_exact room (j.isLt.trans_le l.dest.len) r.one cnt
  have rt := r.keep (z := t) (fun i hi => dec.frame i (by simp; omega))
  obtain ⟨u, readX, valX⟩ := LabelMaterial.fetch_exact 235 p.left 238 rt.left pos lx hx
    ((dec.frame _ (by simp; omega)).trans xs) (ha.trans (by omega))
  have ru := rt.keep (z := u) (fun i hi => readX.frame i (by simp; omega))
  have cu := (readX.frame 238 (by decide)).trans pos
  obtain ⟨v, readY, valY⟩ := LabelMaterial.fetch_exact 236 p.right 238 ru.right cu ly hy
    ((readX.frame _ (by simp; omega)).trans ((dec.frame _ (by simp; omega)).trans ys))
    (hb.trans (by omega))
  obtain ⟨t', arith, val⟩ := p.arithmetic_exact room wide
    ((readY.frame 235 (by decide)).trans valX) valY ha hb
  have mid := (readY.enlarge (show _ ⊆ ({235,236} : Finset ℕ) by decide)).seq arith
  have rt' := ru.keep (z := t') (fun i hi => mid.frame i (by simp; omega))
  have ct' := (mid.frame 238 (by decide)).trans cu
  obtain ⟨z, put, out⟩ := p.store_exact rt'.dest ct' lq hq val ((p.value_bits ha hb).trans wide)
  have sub : temps ⊆ insert (q+j.val) temps := Finset.subset_insert ..
  have last : ({237,q+j.val} : Finset ℕ) ⊆ insert (q+j.val) temps :=
    Finset.insert_subset (sub (by decide)) (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..))
  have decLog : Observed (block LabelMaterial.down) s [none] :=
    Observed.ops _ (by simp [LabelMaterial.down, Named.Op.lower]) rfl
  have ax := read_log 235 p.left rt.left pos lx ((dec.frame _ (by simp; omega)).trans xs)
  have ay := read_log 236 p.right ru.right cu ly
    ((readX.frame _ (by simp; omega)).trans ((dec.frame _ (by simp; omega)).trans ys))
  have opLog : Observed (block p.arithmetic) v [none, none] := by
    cases p <;> exact Observed.ops _ (by simp [arithmetic, Named.Op.lower]) rfl
  exact ⟨z, (dec.enlarge ((show _ ⊆ temps by decide).trans sub)).seq
    ((readX.enlarge ((show _ ⊆ temps by decide).trans sub)).seq
    ((readY.enlarge ((show _ ⊆ temps by decide).trans sub)).seq
    ((arith.enlarge ((show _ ⊆ temps by decide).trans sub)).seq (put.enlarge last)))),
    (put.frame 238 (by simp; omega)).trans ct', out,
    decLog.seq dec rfl (ax.seq readX rfl (ay.seq readY rfl
      (opLog.seq arith rfl (write_log rt'.dest ct' val))))⟩

#print axioms column
#print axioms column_exact

end Pass
end CVPRelease.OtherRows
