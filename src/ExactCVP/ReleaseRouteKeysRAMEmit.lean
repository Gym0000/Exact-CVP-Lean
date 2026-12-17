import ExactCVP.ReleaseRouteKeysRAMPath

/-! # Merging the shifted label with the resident signed packing -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm renaming Memory → Mem, bits → mag, addressBits → addrBits

namespace CVPRelease.RouteKeysRAM

open Slots (Exact)

variable {a : Table} {W : Window} {s v : Mem} {i : Fin a.u} {r p : ℕ}

structure Written (a : Table) (i : Fin a.u) (s : Mem) : Prop where
  key : s (a.keys+i.val) = (a.key i : ℤ)
  flag : s (a.flags+i.val) = ((a.side i).toNat : ℤ)

theorem Layout.packedWord (l : Layout a W) (i : Fin a.u) :
    addrBits (PackRows.key a.w (a.vector i)) ≤ (W.env 0).width :=
  (Nat.size_le.mpr (PackRows.key_lt (a.fits i))).trans (Nat.le_of_succ_le l.shift)

theorem Layout.merged (l : Layout a W) (i : Fin a.u) :
    addrBits (a.key i) ≤ (W.env 0).width := (a.key_width i).trans l.radix.le

theorem Layout.product (l : Layout a W) (i : Fin a.u) :
    mag ((PackRows.scale a.b : ℤ)*((a.R i : ℤ)/2)) ≤ (W.env 0).width := by
  have h : PackRows.scale a.b * (a.R i / 2) ≤ a.key i :=
    Nat.le_add_left _ (PackRows.key a.w (a.vector i))
  have hp : mag ((PackRows.scale a.b * (a.R i / 2) : ℕ) : ℤ) ≤ (W.env 0).width :=
    (Nat.size_le_size h).trans (l.merged i)
  simpa [Int.natCast_ediv] using hp

theorem Table.merge_eq (a : Table) (i : Fin a.u) :
    (a.key i : ℤ) = (PackRows.key a.w (a.vector i) : ℤ) +
      (PackRows.scale a.b : ℤ)*((a.R i : ℤ)/2) := by
  change ((PackRows.key a.w (a.vector i) + PackRows.scale a.b * (a.R i / 2) : ℕ) : ℤ) = _
  simp [Int.natCast_ediv]

theorem Table.flag_eq (a : Table) (i : Fin a.u) :
    ((a.side i).toNat : ℤ) = (a.R i : ℤ)%2 := by
  rw [a.side_nat,Int.natCast_emod,Nat.cast_ofNat]

private theorem readPacked_exact (l : Layout a W) (h : Live a i.val p s)
    (packed : PackedWord a i s) :
    Exact W (block readPacked) s 2 {69,70} (fun v =>
      v 69 = ((a.keys+i.val : ℕ) : ℤ) ∧ v 70 = (PackRows.key a.w (a.vector i) : ℤ)) := by
  have high := l.keysHigh
  have top := l.keysEnd
  have room := l.room
  have key := addressWidth (W := W) (p := a.keys) (by omega)
  have wa := address_word (w := W) (i := a.keys+i.val) (by omega)
  rw [Nat.cast_add] at wa
  have eq : ((a.keys : ℤ)+i.val).toNat = a.keys+i.val := by omega
  have ne : a.keys+i.val ≠ 69 := by omega
  unfold PackedWord at packed
  apply Exact.block
  · simp [readPacked,safeBlock,safeOp,Named.Op.lower,instruction,eval,memoryAddresses,operands,
      Finsupp.update_apply,h.input.keys,h.count,eq,ne,packed,key,wa,l.index i,l.packedWord i]
    omega
  · simp [readPacked,writesIn,Named.Op.lower,writeAddress]
  · simp [readPacked,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,h.input.keys,
      h.count,eq,ne,packed]

structure Outputs (a : Table) (i : Fin a.u) (s : Mem) : Prop where
  dst : s 69 = ((a.keys+i.val : ℕ) : ℤ)
  key : s 70 = (a.key i : ℤ)
  ptr : s 68 = ((a.flags+i.val : ℕ) : ℤ)
  flag : s 73 = ((a.side i).toNat : ℤ)

private theorem combine_exact (l : Layout a W) (h : Live a i.val p s)
    (path : s 67 = (a.R i : ℤ)) (dst : s 69 = ((a.keys+i.val : ℕ) : ℤ))
    (word : s 70 = (PackRows.key a.w (a.vector i) : ℤ)) :
    Exact W (block combine) s 6 low (Outputs a i) := by
  have room := l.room
  have two : mag 2 ≤ (W.env 0).width := address_word (i := 2) (by omega)
  have wf := addressWidth (W := W) (p := a.flags) (by have := l.flagsEnd; omega)
  have wp : addrBits (PackRows.scale a.b) ≤ (W.env 0).width :=
    (PackRows.scale_width _).le.trans l.shift
  have wq : mag ((a.R i : ℤ)/2) ≤ (W.env 0).width := by
    have div : mag ((a.R i / 2 : ℕ) : ℤ) ≤ (W.env 0).width :=
      (Nat.size_le_size (Nat.div_le_self _ _)).trans (l.pathWord i)
    simpa [Int.natCast_ediv] using div
  apply Exact.block
  · simp [combine,safeBlock,safeOp,Named.Op.lower,instruction,eval,memoryAddresses,operands,
      Finsupp.update_apply,path,word,h.power,h.input.flags,h.count,wp,wq,wf,two,
      l.packedWord i,l.pathWord i,l.product i,l.index i]
    omega
  · simp [combine,writesIn,Named.Op.lower,writeAddress,mem_low]
  · constructor <;> simp [combine,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,path,word,
      h.power,h.input.flags,h.count,dst,a.merge_eq i,a.flag_eq i]

private theorem put_exact (l : Layout a W) (o : Outputs a i s) :
    Exact W (block put) s 2 (cell a i) (Written a i) := by
  have high := l.keysHigh
  have endk := l.keysEnd
  have endf := l.flagsEnd
  have room := l.room
  have ne : a.flags+i.val ≠ a.keys+i.val := by
    intro eq
    exact Finset.disjoint_left.mp l.outputs (mem_column a.keys i)
      (eq ▸ mem_column a.flags i)
  have s68 : 68 ≠ a.keys+i.val := by omega
  have s73 : 73 ≠ a.keys+i.val := by omega
  have wk := address_word (w := W) (i := a.keys+i.val) (by omega)
  have wf := address_word (w := W) (i := a.flags+i.val) (by omega)
  rw [Nat.cast_add] at wk wf
  have bit := addressWidth (W := W) (p := (a.side i).toNat)
    ((a.side i).toNat_le.trans (by omega))
  have ek : ((a.keys : ℤ)+i.val).toNat = a.keys+i.val := by omega
  have ef : ((a.flags : ℤ)+i.val).toNat = a.flags+i.val := by omega
  apply Exact.block
  · simp [put,safeBlock,safeOp,Named.Op.lower,instruction,eval,memoryAddresses,operands,
      Finsupp.update_apply,o.dst,o.ptr,o.key,o.flag,ek,ef,s68,s73,wk,wf,bit,l.merged i]
    omega
  · simp [put,writesIn,Named.Op.lower,writeAddress,eval,Finsupp.update_apply,
      o.dst,o.ptr,ek,ef,s68,mem_cell]
  · constructor <;> simp [put,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,
      o.dst,o.key,o.ptr,o.flag,ek,ef,s68,s73,show a.keys ≠ a.flags by omega]

theorem emit_exact (l : Layout a W) (h : Live a i.val p s)
    (packed : PackedWord a i s) (path : s 67 = (a.R i : ℤ)) :
    Exact W emit s (2+(6+2)) (cell a i) (Written a i) := by
  have sub : ({69,70} : Finset ℕ) ⊆ cell a i := by
    simp [Finset.insert_subset_iff,mem_cell,mem_low]
  refine (readPacked_exact l h packed).seq sub ?_
  rintro v f ⟨dst,word⟩
  have cur := h.keep l (f.mono sub)
  refine (combine_exact l cur ((f 67 (by decide)).trans path) dst word).seq low_cell ?_
  exact fun _ _ out => put_exact l out

theorem merge_exact (l : Layout a W) (h : Live a i.val (a.peak (i.val+1)) s)
    (packed : PackedWord a i s) :
    Exact W merge s (3+(3+(2+(6+2)))) (touch a i) (fun v =>
      Live a i.val (a.peak i.val) v ∧ Written a i v) := by
  refine (readPath_exact l h packed).seq Finset.Subset.rfl ?_
  rintro v _ ⟨cur,word,path,flag⟩
  refine (updateMax_exact l cur word path flag).seq Finset.Subset.rfl ?_
  rintro y _ ⟨next,val,route⟩
  exact (emit_exact l next val route).mono cell_touch (fun _ f out => ⟨next.keep l f,out⟩)

/-- A full visit, including both callee headers, all powers, the branch
tracking the maximum path, and the final stores at the original ID. -/
theorem row_exact (l : Layout a W) (h : Live a (i.val+1) (a.peak (i.val+1)) s) :
    Exact W row s a.priceRow (touch a i)
      (fun v => Live a i.val (a.peak i.val) v ∧ Written a i v) := by
  refine (residues_exact l h).seq Finset.Subset.rfl ?_
  rintro v _ ⟨cur,vec⟩
  refine (pack_exact l cur vec).seq cell_touch ?_
  exact fun _ _ z => merge_exact l z.1 z.2

end CVPRelease.RouteKeysRAM
