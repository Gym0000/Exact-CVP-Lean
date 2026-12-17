import ExactCVP.ReleaseLabelMaterialPlaced

namespace CVPRelease.LabelMaterial

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)
open RSA.Machine.Primitives (coinFree)

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {W : Window} {s z : Memory} {p q m k w : ℕ} {x y : Fin m → ℤ}

def subtractOps : Ops :=
  [.add ⟨241, by decide⟩ ⟨241, by decide⟩ ⟨241, by decide⟩,
   .sub ⟨240, by decide⟩ ⟨240, by decide⟩ ⟨241, by decide⟩]

def shiftBody : Text :=
  .seq (block down)
    (.seq (block (fetch ⟨240, by decide⟩ ⟨214, by decide⟩ ⟨238, by decide⟩))
    (.seq (block (fetch ⟨241, by decide⟩ ⟨228, by decide⟩ ⟨238, by decide⟩))
    (.seq (block subtractOps) (block (put ⟨240, by decide⟩ ⟨214, by decide⟩ ⟨238, by decide⟩)))))

/-- The first product has already been written at the base in 214.
Read each word once and overwrite it with the corrected result. -/
def shiftText : Text :=
  .seq (block (init ⟨210, by decide⟩)) (.whilePos ⟨238, by decide⟩ shiftBody)

def shiftTicks (m : ℕ) := 2+(m*(9+3)+3)
def shiftWrites (p m : ℕ) := inner ∪ rg p m

theorem subtract_exact {a b : ℤ} (room : 256 < W.hi) (wide : w+1 ≤ (W.env 0).width)
    (val : s 240 = a) (target : s 241 = b) (ha : bits a ≤ w) (hb : bits b + 1 ≤ w) :
    ∃ z, ExactRun W (block subtractOps) s z 2 {240,241} ∧ z 240 = a-2*b ∧
      bits (a-2*b) ≤ (W.env 0).width := by
  have dbl := bits_add_bound b b (L := bits b) le_rfl le_rfl
  have safe : safeBlock W subtractOps s := by
    simp [subtractOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      operands, memoryAddresses, Finsupp.update_apply, val, target]
    omega
  have wr : writesIn {240,241} subtractOps s := by
    simp [subtractOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_, ?_⟩
  · simp [subtractOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, val, target, two_mul]
  · rw [two_mul]
    exact (bits_sub_bound _ _ ha (dbl.trans hb)).trans wide

structure Shifting (p q : ℕ) (x y : Fin m → ℤ) (k : ℕ) (s : Memory) : Prop where
  one : s 231 = 1
  dest : s 214 = (p : ℤ)
  target : s 228 = (q : ℤ)
  ys : RowAt s q y
  count : s 238 = (k : ℤ)
  before : ∀ j : Fin m, j.val < k → s (p+j.val) = x j
  after : ∀ j : Fin m, k ≤ j.val → s (p+j.val) = x j-2*y j

theorem Shifting.stable (d : Duo W p q m) (v : Shifting p q x y k s) :
    Shifting p q x y k (s.update ctl 1) := by
  have fr := (SameOutside.refl ({256} : Finset ℕ) s).update (a := ctl) (by decide) 1
  have eq (j : Fin m) := fr (p+j.val) (by have := (d.left.slot j).1; simp; omega)
  exact ⟨(fr _ (by decide)).trans v.one, (fr _ (by decide)).trans v.dest,
    (fr _ (by decide)).trans v.target,
    fun j => (fr _ (by have := (d.right.slot j).1; simp; omega)).trans (v.ys j),
    (fr _ (by decide)).trans v.count, fun j h => (eq j).trans (v.before j h),
    fun j h => (eq j).trans (v.after j h)⟩

theorem shift_step (j : Fin m) (d : Duo W p q m) (v : Shifting p q x y (j.val+1) s)
    (hx : Fits w x) (hy : ∀ i, bits (y i) + 1 ≤ w) (wide : w+1 ≤ (W.env 0).width) :
    ∃ z, ExactRun W shiftBody s z 9 (shiftWrites p m) ∧ Shifting p q x y j.val z := by
  have room := d.left.room
  obtain ⟨lp,hp⟩ := d.left.slot j
  obtain ⟨lq,hq⟩ := d.right.slot j
  obtain ⟨a, dec, cnt⟩ := down_exact room (j.isLt.trans_le d.left.len) v.one v.count
  obtain ⟨b, readX, val⟩ := fetch_exact 240 214 238
    ((dec.frame _ (by decide)).trans v.dest) cnt lp hp
    ((dec.frame _ (by simp; omega)).trans (v.before j (Nat.lt_succ_self _))) ((hx j).trans (by omega))
  have pre := (dec.enlarge (show {238} ⊆ inner by decide)).seq (readX.enlarge (by decide))
  have cb := (readX.frame 238 (by decide)).trans cnt
  obtain ⟨c, readY, target⟩ := fetch_exact 241 228 238 ((pre.frame _ (by decide)).trans v.target)
    cb lq hq ((pre.frame _ (by rw [mem_inner]; omega)).trans (v.ys j))
    (by have := hy j; omega)
  obtain ⟨e, sub, result, fits⟩ := subtract_exact room wide
    ((readY.frame 240 (by decide)).trans val) target (hx j) (hy j)
  have tailRun := (readY.enlarge (show _ ⊆ ({240,241} : Finset ℕ) by decide)).seq sub
  have ce := (tailRun.frame 238 (by decide)).trans cb
  have pe := (tailRun.frame 214 (by decide)).trans ((pre.frame _ (by decide)).trans v.dest)
  obtain ⟨z, store, wrote⟩ := put_exact 240 214 238 (by decide) pe ce lp hp result fits
  have low : inner ⊆ insert (p+j.val) inner := Finset.subset_insert ..
  have putSub : ({246,p+j.val} : Finset ℕ) ⊆ insert (p+j.val) inner :=
    Finset.insert_subset (low (by decide)) (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..))
  have path := (dec.enlarge ((show {238} ⊆ inner by decide).trans low)).seq
    ((readX.enlarge ((show _ ⊆ inner by decide).trans low)).seq
    ((readY.enlarge ((show _ ⊆ inner by decide).trans low)).seq
    ((sub.enlarge ((show _ ⊆ inner by decide).trans low)).seq (store.enlarge putSub))))
  have fix (i : ℕ) (hi : i < 238) := path.frame i (by rw [Finset.mem_insert, mem_inner]; omega)
  have other (i : Fin m) (hi : i.val ≠ j.val) := path.frame (p+i.val) (by
    have := (d.left.slot i).1
    rw [Finset.mem_insert, mem_inner]
    omega)
  refine ⟨z, path.enlarge (Finset.insert_subset (Finset.mem_union_right _ (slot_mem p j))
    Finset.subset_union_left), (fix 231 (by decide)).trans v.one,
    (fix 214 (by decide)).trans v.dest, (fix 228 (by decide)).trans v.target, ?_,
    (store.frame 238 (by simp; omega)).trans ce, ?_, ?_⟩
  · intro i
    have := (d.right.slot i).1
    have := d.ne j i
    exact (path.frame _ (by rw [Finset.mem_insert, mem_inner]; omega)).trans (v.ys i)
  · exact fun i hi => (other i (by omega)).trans (v.before i (by omega))
  · intro i hi
    rcases eq_or_lt_of_le hi with eq | lt
    · rw [← show j = i from Fin.ext eq]
      exact wrote
    exact (other i (by omega)).trans (v.after i lt)

theorem shift_exact (d : Duo W p q m) (one : s 231 = 1) (num : s 210 = (m : ℤ))
    (dest : s 214 = (p : ℤ)) (target : s 228 = (q : ℤ))
    (xs : RowAt s p x) (ys : RowAt s q y) (hx : Fits w x)
    (hy : ∀ i, bits (y i)+1 ≤ w) (wide : w+1 ≤ (W.env 0).width) :
    ∃ z, ExactRun W shiftText s z (shiftTicks m) (shiftWrites p m) ∧
      RowAt z p (fun j => x j-2*y j) := by
  obtain ⟨a, start, cnt, _⟩ := init_exact 210 d.left.room d.left.len one num
  have base : Shifting p q x y m a := by
    refine ⟨(start.frame _ (by decide)).trans one, (start.frame _ (by decide)).trans dest,
      (start.frame _ (by decide)).trans target, ?_, cnt, ?_, fun i hi => by omega⟩
    · exact fun i => (start.frame _ (by
        have := (d.right.slot i).1; rw [mem_inner]; omega)).trans (ys i)
    · exact fun i _ => (start.frame _ (by
        have := (d.left.slot i).1; rw [mem_inner]; omega)).trans (xs i)
  obtain ⟨z, loop, done, _⟩ := ExactRun.countdown (r := 238) (I := Shifting p q x y)
    d.left.room (Finset.mem_union_left _ (by decide : ctl ∈ inner)) d.left.len
    (fun _ _ v => v.count) (fun _ _ v => v.stable d)
    (fun j _ hj v => shift_step ⟨j,hj⟩ d v hx hy wide) base
  exact ⟨z, (start.enlarge Finset.subset_union_left).seq loop, fun j => done.after j (Nat.zero_le _)⟩

#print axioms shiftText
#print axioms shift_exact

end CVPRelease.LabelMaterial
