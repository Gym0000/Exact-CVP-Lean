import ExactCVP.ReleaseRouteKeysRAMCode

/-! # Producing all loop constants from the raw header -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm renaming Memory → Mem, bits → mag, addressBits → addrBits

namespace CVPRelease.RouteKeysRAM

open Slots (Exact)

variable {a : Table} {W : Window} {s v : Mem} {i : Fin a.u} {r p : ℕ}

/-- Parameters invariant across calls to the vector key and the packer. -/
structure Config (a : Table) (s : Mem) : Prop where
  input : Input a s
  dim : s 61 = a.n
  width : s 62 = a.w
  exponent : s 63 = a.b
  power : s 64 = (PackRows.scale a.b : ℤ)
  one : s 65 = 1

structure Live (a : Table) (r p : ℕ) (s : Mem) : Prop extends Config a s where
  count : s 60 = (r : ℤ)
  peak : s 66 = (p : ℤ)

theorem Config.keep (h : Config a s) (l : Layout a W) (f : SameOutside (touch a i) s v) :
    Config a v :=
  ⟨h.input.keep l (f.mono touch_sub),(f _ (l.row_free (by decide) (by decide))).trans h.dim,
    (f _ (l.row_free (by decide) (by decide))).trans h.width,
    (f _ (l.row_free (by decide) (by decide))).trans h.exponent,
    (f _ (l.row_free (by decide) (by decide))).trans h.power,
    (f _ (l.row_free (by decide) (by decide))).trans h.one⟩

theorem Live.keep (h : Live a r p s) (l : Layout a W) (f : SameOutside (cell a i) s v) :
    Live a r p v :=
  ⟨h.toConfig.keep l (f.mono cell_touch),
    (f _ (l.local_free (by decide) (by decide))).trans h.count,
    (f _ (l.local_free (by decide) (by decide))).trans h.peak⟩

theorem Layout.word (l : Layout a W) : a.w+1 ≤ (W.env 0).width := by
  have := l.width
  unfold Table.w RouteKey.residueBits
  omega

theorem Layout.shift (l : Layout a W) : a.b+1 ≤ (W.env 0).width := by
  have := l.width
  omega

theorem Layout.level (l : Layout a W) : addrBits a.j ≤ (W.env 0).width :=
  (Setup.size_self _).trans (by have := l.width; omega)

theorem addressWidth (h : p ≤ W.hi) : addrBits p ≤ (W.env 0).width := address_word h

theorem smallWidth (h : p ≤ (W.env 0).width) : addrBits p ≤ (W.env 0).width :=
  (Setup.size_self _).trans h

private theorem dimensions_exact (l : Layout a W) (h : Input a s) :
    Exact W (block dimensions) s 9 regs
      (fun v => v 61 = (a.n : ℤ) ∧ v 62 = (a.w : ℤ) ∧ v 65 = 1) := by
  have room := l.room
  have top := l.dim
  unfold Table.n at top
  have wide := l.width
  have wd := addressWidth (W := W) (p := a.d) (by omega)
  have wm := addressWidth (W := W) (p := a.m) (by omega)
  have wh := address_word (w := W) (i := 15*a.d) (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat] at wh
  have plus : mag ((a.j : ℤ)+2) ≤ (W.env 0).width := by
    simpa using (show mag (((a.j+2 : ℕ) : ℤ)) ≤ (W.env 0).width from smallWidth (by omega))
  have div : mag (((a.j : ℤ)+2)/3) ≤ (W.env 0).width := by
    simpa [Int.natCast_ediv] using
      (show mag ((((a.j+2)/3 : ℕ) : ℤ)) ≤ (W.env 0).width from smallWidth (by omega))
  have one : mag 1 ≤ (W.env 0).width := show 1 ≤ _ by omega
  have two : mag 2 ≤ (W.env 0).width := show 2 ≤ _ by omega
  have three : mag 3 ≤ (W.env 0).width := show 2 ≤ _ by omega
  have fifteen : mag 15 ≤ (W.env 0).width := show 4 ≤ _ by omega
  apply Exact.block
  · simp [dimensions,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,h.dim,h.cols,h.level,wd,wm,wh,l.level,plus,div,one,two,three,fifteen]
    omega
  · simp [dimensions,writesIn,Named.Op.lower,writeAddress,mem_regs]
  · simp [dimensions,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,h.dim,h.cols,h.level,
      Table.n,Table.w,RouteKey.residueBits,Int.natCast_ediv]

private theorem init_exact (l : Layout a W) (h : Input a s)
    (n : s 61 = (a.n : ℤ)) (w : s 62 = (a.w : ℤ)) (unit : s 65 = 1) :
    Exact W (block initArgs) s 5 regs (fun v =>
      v 20 = (a.b : ℤ) ∧ v 60 = (a.u : ℤ) ∧ v 61 = (a.n : ℤ) ∧ v 62 = (a.w : ℤ) ∧
      v 63 = (a.b : ℤ) ∧ v 65 = 1 ∧ v 66 = 0) := by
  have room := l.room
  have ww := l.word
  have wb := l.shift
  have ws : mag ((a.w : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact smallWidth ww
  have wp : mag (((a.w : ℤ)+1)*a.n) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ,← Nat.cast_mul]
    exact smallWidth (Nat.le_of_succ_le wb)
  have one : mag 1 ≤ (W.env 0).width := show 1 ≤ _ by omega
  have zero : mag 0 ≤ (W.env 0).width := Nat.zero_le _
  have wz := smallWidth (Nat.le_of_succ_le ww)
  have wn := address_word l.dim
  simp only [Table.n,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at wn wp
  apply Exact.block
  · simp [initArgs,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,n,w,unit,h.rows,one,zero,wz,ws,wp,wn,addressWidth l.count]
    omega
  · simp [initArgs,writesIn,Named.Op.lower,writeAddress,mem_regs]
  · simp [initArgs,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,n,w,unit,h.rows,
      Table.b,PackRows.keyBits]

private theorem savePower_exact (l : Layout a W) (unit : s 65 = 1)
    (power : s 21 = (PackRows.scale a.b : ℤ)) :
    Exact W (block savePower) s 1 {64} (fun v => v 64 = (PackRows.scale a.b : ℤ)) := by
  have room := l.room
  have one : mag 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wp : addrBits (PackRows.scale a.b) ≤ (W.env 0).width :=
    (PackRows.scale_width _).le.trans l.shift
  apply Exact.block
  · simp [savePower,safeBlock,safeOp,Named.Op.lower,instruction,operands,memoryAddresses,
      unit,power,one,wp]
    omega
  · simp [savePower,writesIn,Named.Op.lower,writeAddress]
  · simp [savePower,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,unit,power]

/-- Compute the shift by b genuine iterations even when u is zero. The
bound on b is a word-width bound, independent of the address ceiling. -/
theorem setup_exact (l : Layout a W) (h : Input a s) :
    Exact W setup s (setupTicks a.b) regs (Live a a.u 0) := by
  refine (dimensions_exact l h).seq Finset.Subset.rfl ?_
  rintro v f ⟨n,w,unit⟩
  have hv := h.keep l (f.mono regs_sub)
  refine (init_exact l hv n w unit).seq Finset.Subset.rfl ?_
  rintro z g ⟨arg,cnt,dim,width,exp,one,zero⟩
  obtain ⟨t,pow,val⟩ := PackRows.power_exact l.room l.shift arg
  have tiny := loop_sub.trans low_regs
  have first : Exact W Setup.powText z (1+(a.b*6+3)) Setup.loopWrites
      (fun t => t 21 = (PackRows.scale a.b : ℤ)) :=
    ⟨t,pow.steps,val,pow.frame,pow.writes⟩
  refine first.seq tiny ?_
  intro y p power
  have unit' := (p 65 (by decide)).trans one
  have sub : ({64} : Finset ℕ) ⊆ regs := by simp [mem_regs]
  apply (savePower_exact l unit' power).mono sub
  intro u q result
  have inp := hv.keep l ((g.trans ((p.mono tiny).trans (q.mono sub))).mono regs_sub)
  exact ⟨⟨inp,(q 61 (by decide)).trans ((p 61 (by decide)).trans dim),
    (q 62 (by decide)).trans ((p 62 (by decide)).trans width),
    (q 63 (by decide)).trans ((p 63 (by decide)).trans exp),result,
    (q 65 (by decide)).trans unit'⟩,
    (q 60 (by decide)).trans ((p 60 (by decide)).trans cnt),
    (q 66 (by decide)).trans ((p 66 (by decide)).trans zero)⟩

end CVPRelease.RouteKeysRAM
