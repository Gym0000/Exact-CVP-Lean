import ExactCVP.ReleaseRouteKeysRAMSize

/-! # The complete returning execution and physical postcondition -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm renaming Memory → Mem, bits → mag, addressBits → addrBits

namespace CVPRelease.RouteKeysRAM

open Slots (Exact)

variable {a : Table} {W : Window} {s v : Mem} {i : Fin a.u} {r p : ℕ}

structure Return (a : Table) (v : Mem) : Prop where
  keys : v 200 = a.keys
  count : v 202 = a.u
  unit : v 203 = 1
  width : v 206 = (a.radixBits : ℤ)
  flags : v 208 = a.flags

/-- Both columns and all the source data coexist at return. -/
structure Result (a : Table) (v : Mem) : Prop extends Return a v where
  input : Input a v
  keysAt : Pilot.B.KeysAt v a.keys a.key
  flagsAt : Pilot.B.KeysAt v a.flags (fun i => (a.side i).toNat)

theorem Result.read (h : Result a v) (i : Fin a.u) : Written a i v :=
  ⟨h.keysAt i,h.flagsAt i⟩

theorem Result.raw (h : Result a v) (i : Fin a.u) :
    v (a.flags+i.val) = (a.R i : ℤ)%2 ∧
    (v (a.flags+i.val) = 0 ∨ v (a.flags+i.val) = 1) := by
  rw [h.flagsAt i,a.flag_eq]
  omega

theorem Result.root (h : Result a v) (hj : a.j = 0) (i : Fin a.u) :
    v (a.keys+i.val) = (RouteWord.merge 1 (a.R i) (fun k => a.X i k % 2) : ℤ) := by
  rw [h.keysAt i,a.root hj]

theorem Result.width_bound (h : Result a v) (i : Fin a.u) :
    0 ≤ v (a.keys+i.val) ∧ v (a.keys+i.val) < (2 : ℤ)^a.radixBits := by
  rw [h.keysAt i]
  exact ⟨Int.natCast_nonneg _,by exact_mod_cast a.key_lt i⟩

private theorem copyPeak_exact (l : Layout a W) (h : Cursor a 0 s) :
    Exact W (block [.mul r[20] r[66] r[65]]) s 1 low (fun v => v 20 = (a.peak 0 : ℤ)) := by
  have room := l.room
  apply Exact.block
  · simp [safeBlock,safeOp,Named.Op.lower,instruction,memoryAddresses,operands,h.live.peak,
      h.live.one,l.peakWord,l.unitWord]
    omega
  · simp [writesIn,Named.Op.lower,writeAddress,mem_low]
  · simp [evalBlock,Named.Op.lower,eval,Finsupp.update_apply,h.live.peak,h.live.one]

private theorem return_exact (l : Layout a W) (h : Input a s) (one : s 65 = 1)
    (exp : s 63 = (a.b : ℤ)) (len : s 21 = (a.pathBits : ℤ)) :
    Exact W (block returnOps) s 5 low (Return a) := by
  have room := l.room
  have wk := addressWidth (W := W) (p := a.keys) (by have := l.keysEnd; omega)
  have wf := addressWidth (W := W) (p := a.flags) (by have := l.flagsEnd; omega)
  have wb := smallWidth (Nat.le_of_succ_le l.shift)
  have wl : addrBits a.pathBits ≤ (W.env 0).width := smallWidth (by have := l.width; omega)
  apply Exact.block
  · simp [returnOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,memoryAddresses,operands,
      Finsupp.update_apply,h.keys,h.rows,h.flags,one,exp,len,l.unitWord,wk,wf,wb,wl,
      addressWidth l.count]
    omega
  · simp [returnOps,writesIn,Named.Op.lower,writeAddress,mem_low]
  · constructor <;> simp [returnOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,h.keys,
      h.rows,h.flags,one,exp,len,Table.radixBits]

/-- The final width computation has no high writes. It does not rely on
any scratch word left by the last row, so it also works for zero rows. -/
theorem finish_exact (l : Layout a W) (h : Cursor a 0 s) :
    Exact W finish s (finishTicks a.pathBits) low (Result a) := by
  have size : a.pathBits ≤ (W.env 0).width := by have := l.width; omega
  have sub := low_regs.trans (regs_sub (a := a))
  refine (copyPeak_exact l h).seq Finset.Subset.rfl ?_
  intro t f arg
  rw [a.pathBits_eq] at size
  have measured := Clock.size_exact l.room (by have := l.width; omega) size arg
  rw [← a.pathBits_eq] at measured
  refine measured.seq loop_sub ?_
  intro y g len
  have fr := f.trans (g.mono loop_sub)
  have input := h.live.input.keep l (fr.mono sub)
  have one := (fr 65 (by rw [mem_low]; decide)).trans h.live.one
  have exp := (fr 63 (by rw [mem_low]; decide)).trans h.live.exponent
  apply (return_exact l input one exp len).mono Finset.Subset.rfl
  intro z q out
  have done (t : Fin a.u) := (h.done t (Nat.zero_le _)).regs l ((fr.trans q).mono low_regs)
  exact ⟨out,input.keep l (q.mono sub),fun t => (done t).key,fun t => (done t).flag⟩

/-- Exact clock, final frame and write confinement for all prefixes. -/
theorem table_exact (l : Layout a W) (h : Input a s) :
    Exact W text s a.clock (writes a) (Result a) := by
  refine (setup_exact l h).seq regs_sub ?_
  intro v _ init
  refine (loop_exact l init).seq Finset.Subset.rfl ?_
  exact fun _ _ endLoop => (finish_exact l endLoop).mono (low_regs.trans regs_sub)
    (fun _ _ result => result)

/-- Composable RSA.RAM.Lib execution at the exact instruction budget. -/
theorem table_run (l : Layout a W) (h : Input a s) :
    Runs W text s a.clock (writes a) (Result a) := (table_exact l h).runs

#print axioms Table.clock
#print axioms row_exact
#print axioms table_exact
#print axioms table_run

end CVPRelease.RouteKeysRAM
