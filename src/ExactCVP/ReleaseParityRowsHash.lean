import ExactCVP.ReleaseParityRowsHashRows

/-!
# Order-independent descriptor contract for the actual pilot hash code

The read-only ranges may appear in any order below the key buffers.
Only the hash client uses registers 40 through 45. Its frame still protects
the converter's calling convention and all thirteen descriptor words.
-/

namespace CVPRelease.ParityRows

open LinftySVP.Algorithm (Memory addressBits bits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives (coinFree)
open Edge (TableAt FitsTable ExactRun)
open Split (IntTable)
open Pilot

open B.HashRAM
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {W : Window} {s z : Memory} {ep ap xp l r h j out u n k : ℕ}
  {I : R.Input u n k}

def hashWrites (l r u : ℕ) := work 46 ∪ rg l u ∪ rg r u

theorem mem_hashWrites {d : ℕ} : d ∈ hashWrites l r u ↔
    (((20 ≤ d ∧ d < 46) ∨ d = 256) ∨ l ≤ d ∧ d < l+u) ∨ r ≤ d ∧ d < r+u := by
  simp only [hashWrites, Finset.mem_union, mem_rg, in_work]

/-- Address and capacity facts for the hash, independently of the converter. -/
structure HashLayout (W : Window) (ep ap xp l r u n k : ℕ) : Prop where
  eHigh : 256 < ep
  aHigh : 256 < ap
  xHigh : 256 < xp
  eEnd : ep+k ≤ l
  aEnd : ap+k*n ≤ l
  xEnd : xp+u*n ≤ l
  left : l+u ≤ r
  right : r+u ≤ W.hi
  keys : 2^k ≤ W.hi

theorem HashLayout.low (g : HashLayout W ep ap xp l r u n k) : 256 < l :=
  g.xHigh.trans_le ((Nat.le_add_right ..).trans g.xEnd)

theorem HashInputs.keep (d : HashInputs ep ap xp l r h j out I s)
    (g : HashLayout W ep ap xp l r u n k) (f : SameOutside (hashWrites l r u) s z) :
    HashInputs ep ap xp l r h j out I z := by
  have lo := g.low
  have sep := g.left
  have pre (p : ℕ) (hp : 256 < p) (endp : p < l) : z p = s p :=
    f p (by rw [mem_hashWrites]; omega)
  refine ⟨desc_keep d.desc (fun a ha hb => f a (by rw [mem_hashWrites]; omega)),
    tagged_keep d.offset ?_, tagged_keep d.matrix ?_, tagged_keep d.points ?_⟩
  · intro p hp endp
    rw [List.length_ofFn] at endp
    exact pre p (g.eHigh.trans_le hp) (endp.trans_le g.eEnd)
  · intro p hp endp
    rw [R.Input.flat_length] at endp
    exact pre p (g.aHigh.trans_le hp) (endp.trans_le g.aEnd)
  · intro p hp endp
    rw [R.Input.flat_length] at endp
    exact pre p (g.xHigh.trans_le hp) (endp.trans_le g.xEnd)

/-- Narrow the original initialization footprint to the actual register bank. -/
theorem record_init_exact (n : ℕ) (room : 256 < W.hi) (hu : u ≤ W.hi) (hx : xp ≤ W.hi)
    (ru : s 202 = (u : ℤ)) (rx : s 208 = (xp : ℤ)) :
    ∃ z, ExactRun W (block recordInit) s z 4 (work 46) ∧ cursor u n xp 0 z := by
  have safe : safeBlock W recordInit s := by
    simp [recordInit, safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
      operands, Finsupp.update_apply, ru, rx]
    repeat' apply And.intro
    all_goals first | omega | apply operandBound; omega
  have wr : writesIn (work 46) recordInit s := by
    simp [recordInit, writesIn, Named.Op.lower, writeAddress, in_work]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  simp [recordInit, cursor, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, ru, rx]

theorem record_exact (g : HashLayout W ep ap xp l r u n k)
    (d : HashInputs ep ap xp l r h j out I s) (i : Fin u)
    (inv : cursor u n xp i.val s) :
    ∃ z, ExactRun W recordBody s z (rowTicks k n + (5+2))
        (work 46 ∪ {l+i.val, r+i.val}) ∧
      cursor u n xp (i.val+1) z ∧ z (l+i.val) = (I.f i : ℤ) ∧ z (r+i.val) = (I.g i : ℤ) := by
  have lo := g.low
  have hl := g.left
  have hr := g.right
  have ex := g.xHigh
  have he := g.eEnd
  have ha := g.aEnd
  have hx := g.xEnd
  have bd := rowEnd i hx
  obtain ⟨rn, _, rk, _, _, re, ra, _, rl, rr, _⟩ := d.desc
  obtain ⟨y, row, plain, masked⟩ := row_exact g.eHigh g.aHigh (by omega) (by omega)
    (by omega) (by omega) g.keys rn rk re ra inv.2.1
    (ofFn_bits d.offset) (flat_bits d.matrix) (flat_bits d.points i)
  have fy := row.frame
  have cur : cursor u n xp i.val y := by
    simp only [cursor, fy 40 (by simp [in_work]), fy 41 (by simp [in_work]),
      fy 42 (by simp [in_work]), fy 43 (by simp [in_work])]
    exact inv
  obtain ⟨v, next, advanced, p, q⟩ :=
    (straight_block recordNext (by simp [recordNext, Named.Op.lower])).exact_run
      (recordNext_run (w := W) i (by omega) (by omega) (by omega) (by omega)
        ((fy 201 (by simp [in_work])).trans rn) ((fy 209 (by simp [in_work])).trans rl)
        ((fy 210 (by simp [in_work])).trans rr) cur)
  obtain ⟨hb, hc⟩ := B.hash_keys_lt I.e I.a (I.x i)
  obtain ⟨z, store, keys⟩ :=
    (straight_block recordStores (by simp [recordStores, Named.Op.lower])).exact_run
      (recordStores_run (by omega) (by omega) (by omega)
        (hb.le.trans g.keys) (hc.le.trans g.keys) p q
        ((next.frame 33 (by simp)).trans plain) ((next.frame 34 (by simp)).trans masked))
  have sub : Finset.Ico 40 46 ⊆ work 46 := by
    intro a ha'
    rw [Finset.mem_Ico] at ha'
    rw [in_work]
    omega
  have path := (row.enlarge (work_mono (by decide : 40 ≤ 46) |>.trans
    (Finset.subset_union_left (s₂ := ({l+i.val, r+i.val} : Finset ℕ))))).seq
    ((next.enlarge (sub.trans Finset.subset_union_left)).seq
      (store.enlarge Finset.subset_union_right))
  refine ⟨z, path, ?_, keys⟩
  have keep (a : ℕ) (ha' : a ≤ 256) : z a = v a := store.frame a (by simp; omega)
  simp only [cursor, keep 40 (by decide), keep 41 (by decide), keep 42 (by decide),
    keep 43 (by decide)]
  exact advanced

theorem record_step (g : HashLayout W ep ap xp l r u n k)
    (d : HashInputs ep ap xp l r h j out I s) (i : Fin u)
    (inv : recordInv I.e I.a I.x xp l r i.val s) :
    ∃ z, ExactRun W recordBody s z (rowTicks k n + (5+2)) (hashWrites l r u) ∧
      recordInv I.e I.a I.x xp l r (i.val+1) z := by
  obtain ⟨z, path, cur, keys⟩ := record_exact g d i inv.1
  have sub : work 46 ∪ ({l+i.val, r+i.val} : Finset ℕ) ⊆ hashWrites l r u := by
    intro a ha
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, in_work] at ha
    rw [mem_hashWrites]
    omega
  refine ⟨z, path.enlarge sub, cur, ?_⟩
  intro t ht
  by_cases eq : t = i
  · subst t
    exact keys
  have ne : t.val ≠ i.val := fun e => eq (Fin.ext e)
  have prev := inv.2 t (by omega)
  have low := g.low
  have sep := g.left
  refine ⟨(path.frame _ ?_).trans prev.1, (path.frame _ ?_).trans prev.2⟩ <;>
    simp only [Finset.mem_union, in_work, Finset.mem_insert, Finset.mem_singleton] <;> omega

/-- Exact execution of the unchanged pilot hash at either draw layout. -/
theorem hash_exact (g : HashLayout W ep ap xp l r u n k)
    (d : HashInputs ep ap xp l r h j out I s) :
    ∃ z, ExactRun W B.hashCode s z (hashTicks u n k) (hashWrites l r u) ∧
      HashInputs ep ap xp l r h j out I z ∧ HasKeys l r I z := by
  have lo := g.low
  have hl := g.left
  have hr := g.right
  have hx := g.xEnd
  have room : 256 < W.hi := by omega
  have bound : u ≤ W.hi := by omega
  obtain ⟨y, init, cur⟩ := record_init_exact n room bound (by omega : xp ≤ W.hi)
    d.desc.2.1 d.desc.2.2.2.2.2.2.2.1
  have sub : work 46 ⊆ hashWrites l r u :=
    Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  have start := init.enlarge sub
  have loop : ∃ z, ExactRun W (.whilePos 40 recordBody) y z
      (u*((rowTicks k n + (5+2))+3)+3) (hashWrites l r u) ∧
      recordInv I.e I.a I.x xp l r u z := by
    apply forward_exact (I := recordInv I.e I.a I.x xp l r) room
      (sub (ctrl_work _)) bound ⟨cur, fun a ha => by omega⟩
    · exact fun _ _ v => v.1.1
    · exact fun _ _ v => record_stable lo (by omega) v
    · exact fun i _ f v => record_step g (d.keep g (start.frame.trans f)) i v
  obtain ⟨z, tail, done⟩ := loop
  have path := start.seq tail
  exact ⟨z, path, d.keep g path.frame, fun i => (done.2 i i.isLt).1,
    fun i => (done.2 i i.isLt).2⟩

theorem hash_run_desc (g : HashLayout W ep ap xp l r u n k)
    (d : HashInputs ep ap xp l r h j out I s) :
    Runs W B.hashCode s (hashTicks u n k) (hashWrites l r u)
      (fun z => HashInputs ep ap xp l r h j out I z ∧ HasKeys l r I z) ∧
    PrefixIn B.hashCode s (hashTicks u n k) (hashWrites l r u) := by
  obtain ⟨_, path, res⟩ := hash_exact g d
  exact ⟨path.runs res, path.writes⟩

#print axioms B.hashCode
#print axioms record_exact
#print axioms record_step
#print axioms hash_exact
#print axioms hash_run_desc

end CVPRelease.ParityRows
