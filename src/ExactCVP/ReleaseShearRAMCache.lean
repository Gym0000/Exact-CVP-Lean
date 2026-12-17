import ExactCVP.ReleaseShearRAMShear

/-! # Using a full resident cache or a selected prefix -/

namespace CVPRelease.ShearRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {n k w : ℕ} {W : Window} {p : Pointers} {C : LevelReuse.Cache n}
  {T : ZM n n} {hk : k ≤ n} {m u : Memory}

/-- Physical storage of the two entire integer cache arrays and T.
The other fields of the cache have no memory representation requirement. -/
structure CacheAt (p : Pointers) (C : LevelReuse.Cache n) (T : ZM n n) (m : Memory) : Prop where
  lines : WordsAt m p.line (zm (m := n) (d := n) C.entries)
  targets : WordsAt m p.target (vw C.target)
  matrix : WordsAt m p.matrix (zm T)

/-- Address the selected row without any repacking. -/
def selectRow (p : Pointers) (i : Fin n) : Pointers :=
  ⟨p.line + i.val*n,p.target + i.val,p.matrix,p.dst⟩

theorem CacheAt.single (c : CacheAt p C T m) (i : Fin n)
    (count : m 210 = (n : ℤ)) (index : m 211 = (i.val : ℤ))
    (line : m 212 = ((p.line+i.val*n : ℕ) : ℤ)) (target : m 213 = ((p.target+i.val : ℕ) : ℤ))
    (mat : m 214 = (p.matrix : ℤ)) (dest : m 215 = (p.dst : ℤ)) :
    Input (selectRow p i) (fromCache C T i) m :=
  ⟨⟨count,mat,matrix_rows c.lines i,CenterRAM.coord_fields.mp c.targets i,c.matrix⟩,
    index,line,target,dest⟩

theorem CacheAt.batch (c : CacheAt p C T m) (hk : k ≤ n)
    (count : m 210 = (n : ℤ)) (cut : m 211 = (k : ℤ))
    (line : m 212 = (p.line : ℤ)) (target : m 213 = (p.target : ℤ))
    (mat : m 214 = (p.matrix : ℤ)) (dest : m 215 = (p.dst : ℤ)) :
    BatchInput p C T hk m := by
  refine ⟨count,cut,line,target,mat,dest,?_,?_,c.matrix⟩
  · apply (words_rows (fun i => vw (cacheLines C hk i)) (stride := n) (by simp [vw])).mpr
    exact fun i => matrix_rows c.lines (i.castLE hk)
  · exact CenterRAM.coord_fields.mpr fun i => CenterRAM.coord_fields.mp c.targets (i.castLE hk)

/-- In addition to the encoded row, the raw divisor is still resident,
the column count has reached n and the cursor is at the exclusive end. -/
theorem runs_final {x : Row n} (b : Bounds W p x w) (d : Input p x m) :
    Runs W text m (ticks n w) (writes p.dst n) (fun u =>
      WordsAt u p.dst x.words ∧ u 60 = x.divisor ∧ u 61 = ((p.dst+rowLen n : ℕ) : ℤ) ∧
      u 62 = (n : ℤ) ∧ u 63 = 0) := by
  unfold text ticks writes
  refine thenRun (setup_run b d) (bank_sub le_rfl) ?_
  intro u _ h
  have done : Runs W core u (coreTicks n w) (footprint 70 p.dst (rowLen n)) (Cursor p x n 0) :=
    (header_run b h).seq_same fun _ _ head => columns_final b head
  apply done.mono (foot_le (by decide) le_rfl le_rfl) le_rfl
  intro v _ c
  refine ⟨c.filled.words,c.live.den,?_,c.col,c.left⟩
  rw [c.ptr]
  unfold CenterRAM.slot rowLen
  omega

/-- An empty cut never inspects n, the three sources or any cache data.
This statement even permits a zero-width data window. -/
theorem zero_cut {dst : ℕ} (high : 257 < dst) (top : dst ≤ W.hi)
    (cut : m 211 = 0) (dest : m 215 = (dst : ℤ)) :
    Runs W batchText m 7 (rg 80 4 ∪ {ctl}) (fun u =>
      u 80 = 0 ∧ u 81 = (dst : ℤ) ∧ ∀ j, 257 ≤ j → u j = m j) := by
  let E := rg 80 4 ∪ {ctl}
  have room : 256 < W.hi := by omega
  have ctrl : ctl ∈ E := Finset.mem_union_right _ (Finset.mem_singleton_self _)
  let I := fun (a : ℕ) (u : Memory) => a = 0 ∧ u 80 = 0 ∧ u 81 = (dst : ℤ)
  have init : Runs W (block batchInit) m 4 E (I 0) := by
    refine Runs.block batchInit ?_ ?_ ⟨rfl,?_,?_⟩
    · have wp := address_word top
      have one : 1 ≤ (W.env 0).width := by simp [Window.env]
      simp at wp
      simp [batchInit, safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
        operands, Finsupp.update_apply, cut, dest]
      omega
    · simp [E, batchInit, writesIn, writeAddress, Named.Op.lower]
    all_goals simp [batchInit, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, cut, dest]
  have endRun : Runs W batchText m 7 E (I 0) := by
    refine init.seq_same (j := 3) ?_
    intro u _ h
    have loop := Runs.countdown (r := r[80]) (body := batchBody) (ticks := 0)
      (I := I) room ctrl (Nat.zero_le _) h
      (fun _ _ v => by rw [v.1]; exact v.2.1)
      (fun _ _ v => ⟨v.1,by simpa [show ctl = 256 from rfl,Finsupp.update_apply] using v.2.1,
        by simpa [show ctl = 256 from rfl,Finsupp.update_apply] using v.2.2⟩)
      (fun _ _ no => (Nat.not_lt_zero _ no).elim)
    simpa using loop
  exact endRun.result fun _ fr h => ⟨h.2.1,h.2.2,fun j hi => fr j (by
    simp only [E,Finset.mem_union,mem_rg,Finset.mem_singleton,show ctl = 256 from rfl]
    omega)⟩

#print axioms selectRow
#print axioms CacheAt.single
#print axioms CacheAt.batch
#print axioms runs_final
#print axioms zero_cut
end CVPRelease.ShearRAM
