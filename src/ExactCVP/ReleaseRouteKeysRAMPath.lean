import ExactCVP.ReleaseRouteKeysRAMCalls

/-! # Read one path and update its running maximum at constant cost -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm renaming Memory → Mem, bits → mag, addressBits → addrBits

namespace CVPRelease.RouteKeysRAM

open Slots (Exact)

variable {a : Table} {W : Window} {s v : Mem} {i : Fin a.u} {r p : ℕ}

theorem Layout.pathWord (l : Layout a W) (i : Fin a.u) :
    addrBits (a.R i) ≤ (W.env 0).width :=
  (a.path_bound i).trans (by have := l.width; omega)

theorem Layout.peakWord (l : Layout a W) (r : ℕ) :
    addrBits (a.peak r) ≤ (W.env 0).width := by
  have h : (a.peak r).size ≤ a.pathBits :=
    (Nat.size_le_size (a.peak_le r)).trans a.pathBits_eq.ge
  exact h.trans (by have := l.width; omega)

theorem Layout.pathDiff (l : Layout a W) (i : Fin a.u) :
    mag ((a.R i : ℤ) - a.peak (i.val+1)) ≤ (W.env 0).width := by
  have p : mag (a.peak (i.val+1) : ℤ) ≤ a.pathBits :=
    (Nat.size_le_size (a.peak_le _)).trans a.pathBits_eq.ge
  exact (bits_sub_bound _ _ (show mag (a.R i : ℤ) ≤ a.pathBits from a.path_bound i) p).trans
    (by have := l.width; omega)

theorem readPath_exact (l : Layout a W) (h : Live a i.val (a.peak (i.val+1)) s)
    (packed : PackedWord a i s) :
    Exact W (block readPath) s 3 (touch a i) (fun v =>
      Live a i.val (a.peak (i.val+1)) v ∧ PackedWord a i v ∧
      v 67 = (a.R i : ℤ) ∧ v 68 = (a.R i : ℤ) - a.peak (i.val+1)) := by
  have room := l.room
  have high := l.pathsHigh
  have top := l.pathsEnd
  have endp : a.paths+i.val < W.hi := by omega
  have wp := addressWidth (W := W) (p := a.paths) (by omega)
  have wa := address_word endp.le
  rw [Nat.cast_add] at wa
  have eq : ((a.paths : ℤ)+i.val).toNat = a.paths+i.val := by omega
  have ne : a.paths+i.val ≠ 67 := by omega
  have raw : Exact W (block readPath) s 3 {67,68} (fun v =>
      v 67 = (a.R i : ℤ) ∧ v 68 = (a.R i : ℤ) - a.peak (i.val+1)) := by
    apply Exact.block
    · simp [readPath,safeBlock,safeOp,Named.Op.lower,instruction,eval,memoryAddresses,operands,
        Finsupp.update_apply,h.input.paths,h.count,h.peak,eq,ne,h.input.pathsAt i,
        wp,wa,l.index i,l.pathWord i,l.peakWord]
      omega
    · simp [readPath,writesIn,Named.Op.lower,writeAddress]
    · simp [readPath,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,h.input.paths,
        h.count,h.peak,eq,ne,h.input.pathsAt i]
  have sub : ({67,68} : Finset ℕ) ⊆ low := by simp [Finset.insert_subset_iff,mem_low]
  apply raw.mono ((sub.trans low_cell).trans cell_touch)
  intro v f path
  have saved : v (a.keys+i.val) = s (a.keys+i.val) :=
    f _ (by simp only [Finset.mem_insert,Finset.mem_singleton]; have := l.keysHigh; omega)
  exact ⟨h.keep (i := i) l (f.mono (sub.trans low_cell)),saved.trans packed,path⟩

private theorem copy_exact (l : Layout a W) (path : s 67 = (a.R i : ℤ)) :
    Exact W (block copyPath) s 2 {66,256} (fun v => v 66 = (a.R i : ℤ)) := by
  have room := l.room
  have zero : mag 0 ≤ (W.env 0).width := Nat.zero_le _
  apply Exact.block
  · simp [copyPath,safeBlock,safeOp,Named.Op.lower,instruction,eval,memoryAddresses,
      operands,Finsupp.update_apply,path,l.pathWord i,zero]
    omega
  · simp [copyPath,writesIn,Named.Op.lower,writeAddress]
  · simp [copyPath,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,path]

/-- Both arms cost three ticks. On equality the compiler's transfer writes
the control cell but the previously measured maximum stays in 66. -/
theorem updateMax_exact (l : Layout a W) (h : Live a i.val (a.peak (i.val+1)) s)
    (packed : PackedWord a i s) (path : s 67 = (a.R i : ℤ))
    (flag : s 68 = (a.R i : ℤ) - a.peak (i.val+1)) :
    Exact W updateMax s 3 (touch a i) (fun v =>
      Live a i.val (a.peak i.val) v ∧ PackedWord a i v ∧ v 67 = (a.R i : ℤ)) := by
  have test : mag (s 68) ≤ (W.env 0).width := flag ▸ l.pathDiff i
  have raw : Exact W updateMax s 3 {66,256} (fun v => v 66 = (a.peak i.val : ℤ)) := by
    rw [a.peak_step]
    by_cases more : a.peak (i.val+1) < a.R i
    · rw [max_eq_right more.le]
      exact Clock.positive (r := r[68]) (by change 0 < s 68; omega) l.room test
        (copy_exact l path)
    · rw [max_eq_left (not_lt.mp more)]
      apply Clock.skipBranch (r := r[68]) (by change ¬0 < s 68; omega) l.room test (by decide)
      simp [show ctl = 256 from rfl,h.peak]
  have sub : ({66,256} : Finset ℕ) ⊆ touch a i := by
    simp [Finset.insert_subset_iff,touch,mem_cell,mem_low]
  apply raw.mono sub
  intro v f peak
  have keep : v (a.keys+i.val) = s (a.keys+i.val) :=
    f _ (by simp only [Finset.mem_insert,Finset.mem_singleton]; have := l.keysHigh; omega)
  exact ⟨⟨h.toConfig.keep l (f.mono sub),(f 60 (by decide)).trans h.count,peak⟩,
    keep.trans packed,(f 67 (by decide)).trans path⟩

end CVPRelease.RouteKeysRAM
