import ExactCVP.ReleaseGroupsCore

/-! Operand bounds and actual steps for entry, the two indirect loads, and
the data-dependent start of a new run. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.Groups

variable {w : Window} {u src dst out k n a c j : ℕ} {f : Fin u → ℕ}
variable {m v : Memory} {ys xs : List (Fin u)} {ds : List Desc} {d : Desc}

theorem setup_run (room : 256 < w.hi) (hu : u ≤ w.hi) (rows : m 202 = (u : ℤ)) :
    Runs w (block setup) m 6 startup
      (fun s => Position 0 u s ∧ s 22 = 0 ∧ s 26 = 0 ∧ s 30 = 0) := by
  have wu : addressBits u ≤ (w.env 0).width := address_word hu
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  apply Runs.block
  · simp [setup, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, rows, wu, w1, show bits (0 : ℤ) = 0 from rfl]
    omega
  · simp [setup, writesIn, Named.Op.lower, Op.writeAddress, startup]
  · refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      simp [setup, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, rows]

theorem fetch_run (lay : Layout w src dst out f) (len : ys.length = u)
    (data : Input m src dst out f ys) (hk : k < ys.length) (idx : m 20 = (k : ℤ)) :
    Runs w (block fetch) m 4 (rg 24 2) (fun s => s 25 = (f ys[k] : ℤ)) := by
  have bound := lay.destEnd
  have low := lay.destHigh
  have high := lay.sourceHigh
  have stop := lay.sourceEnd
  have room := lay.room
  have id := (Radix.ids_iff.mpr data.ids) k hk
  have key := data.keys ys[k]
  have ptr : ((dst : ℤ)+(k : ℤ)).toNat = dst+k := by omega
  have other (a : ℕ) (ha : a ≤ 256) : src+ys[k].val ≠ a := by omega
  have addr : ((src : ℤ)+(ys[k].val : ℤ)).toNat = src+ys[k].val := by omega
  have diff : dst+k ≠ 24 := by omega
  have wd : addressBits dst ≤ (w.env 0).width := address_word (by omega)
  have wk : addressBits k ≤ (w.env 0).width := address_word (by omega)
  have ws : addressBits src ≤ (w.env 0).width := address_word (by omega)
  have wi : addressBits ys[k].val ≤ (w.env 0).width := address_word (by omega)
  have wf : addressBits (f ys[k]) ≤ (w.env 0).width := lay.keys _
  have wa : bits ((dst : ℤ)+(k : ℤ)) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := dst+k) (by omega)
  have wb : bits ((src : ℤ)+(ys[k].val : ℤ)) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := src+ys[k].val) (by omega)
  apply Runs.block
  · simp [fetch, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, data.dest, data.source, idx, ptr, addr,
      diff, other, id, key, wd, wk, ws, wi, wf, wa, wb]
    omega
  · simp [fetch, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [fetch, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, data.dest,
      data.source, idx, ptr, addr, diff, other, id, key]

variable {p e g : ℕ}

/-- The two possible guard computations, with the positive gap measured in key units. -/
def Gap (p e c g : ℕ) : Prop :=
  (p = 0 ∧ e = 0 ∧ g = 1) ∨ (p ≤ c ∧ e = 1 ∧ g = c-p)

theorem Gap.width (h : Gap p e c g) (room : 256 < w.hi)
    (wc : c.size ≤ (w.env 0).width) : bits (g : ℤ) ≤ (w.env 0).width := by
  rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact address_word (by omega)
  · exact (Nat.size_le_size (Nat.sub_le c p)).trans wc

theorem test_run (room : 256 < w.hi) (wc : c.size ≤ (w.env 0).width) (gap : Gap p e c g)
    (prev : m 26 = (p : ℤ)) (seen : m 30 = (e : ℤ))
    (unit : m 23 = 1) (key : m 25 = (c : ℤ)) :
    Runs w (block test) m 4 ({24,27} : Finset ℕ) (fun s => s 27 = (g : ℤ)) := by
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have w0 : bits (0 : ℤ) = 0 := rfl
  have word : addressBits c ≤ (w.env 0).width := wc
  have le : p ≤ c := by unfold Gap at gap; omega
  have wp : addressBits p ≤ (w.env 0).width := (Nat.size_le_size le).trans wc
  have wg : bits ((c : ℤ)-(p : ℤ)) ≤ (w.env 0).width := by
    rw [← Int.natCast_sub le]
    exact (Nat.size_le_size (Nat.sub_le c p)).trans wc
  apply Runs.block
  · rcases gap with ⟨rfl,rfl,_⟩ | ⟨_,rfl,_⟩ <;>
      simp [test, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
        operands, Finsupp.update_apply, key, seen, prev, unit, word, w0, w1, wp, wg] <;> omega
  · simp [test, writesIn, Named.Op.lower, Op.writeAddress]
  · rcases gap with ⟨rfl,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ <;>
      simp [test, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
        key, seen, prev, unit, Int.natCast_sub le]

def readRegs : Finset ℕ := {24,25,27}

theorem read_sub : readRegs ⊆ regs := by
  simp [readRegs, Finset.insert_subset_iff, mem_regs]

theorem inspect_run (lay : Layout w src dst out f) (len : ys.length = u)
    (data : Input m src dst out f ys) (hk : k < ys.length) (pos : Position k j m)
    (gap : Gap p e (f ys[k]) g) (prev : m 26 = (p : ℤ)) (seen : m 30 = (e : ℤ)) :
    Runs w inspectID m 8 readRegs (fun s => s 25 = (f ys[k] : ℤ) ∧ s 27 = (g : ℤ)) := by
  have sub : rg 24 2 ⊆ readRegs := by
    intro i hi
    rw [mem_rg] at hi
    simp only [readRegs, Finset.mem_insert, Finset.mem_singleton]
    omega
  refine ((fetch_run lay len data hk pos.idx).mono sub le_rfl (next := fun s =>
    s 25 = (f ys[k] : ℤ) ∧ s 26 = (p : ℤ) ∧ s 30 = (e : ℤ) ∧ s 23 = 1) ?_).seq_same (j := 4) ?_
  · intro s fr key
    exact ⟨key, (fr _ (by simp)).trans prev, (fr _ (by simp)).trans seen,
      (fr _ (by simp)).trans pos.unit⟩
  · rintro s _ ⟨key, old, flag, unit⟩
    exact (test_run lay.room (lay.keys _) gap old flag unit key).mono
      (by simp [readRegs, Finset.insert_subset_iff]) le_rfl
      (fun _ fr h => ⟨(fr _ (by simp)).trans key, h⟩)

def branchRegs : Finset ℕ := {22,27,28,ctl}

theorem branch_sub : branchRegs ⊆ regs := by
  simp [branchRegs, Finset.insert_subset_iff, mem_regs, show ctl = 256 from rfl]

theorem renew_run (room : 256 < w.hi) (hk : k < w.hi) (hn : n ≤ k)
    (idx : m 20 = (k : ℤ)) (unit : m 23 = 1) (count : m 22 = (n : ℤ)) :
    Runs w (block renew) m 3 branchRegs
      (fun s => s 22 = ((n+1 : ℕ) : ℤ) ∧ s 28 = (k : ℤ) ∧ s 27 = 0) := by
  have wk : addressBits k ≤ (w.env 0).width := address_word hk.le
  have wn : addressBits n ≤ (w.env 0).width := address_word (hn.trans hk.le)
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  apply Runs.block
  · simp [renew, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, idx, unit, count, wk, wn, w1, show bits (0 : ℤ) = 0 from rfl]
    omega
  · simp [renew, writesIn, Named.Op.lower, Op.writeAddress, branchRegs]
  · simp [renew, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, idx, unit, count]

theorem branch_off (room : 256 < w.hi) (zero : m 27 = 0) :
    Runs w branch m 3 {ctl} (fun s => s 27 = 0) := by
  have off : ¬0 < m (r[27] : Fin 256).val := by change ¬0 < m 27; omega
  have wide : bits (m (r[27] : Fin 256).val) ≤ (w.env 0).width := by
    change bits (m 27) ≤ _
    rw [zero]
    exact Nat.zero_le _
  exact ⟨_, 3, Steps.whileDone off room wide, le_rfl,
    by simp [Finsupp.update_apply, show ctl = 256 from rfl, zero],
    (SameOutside.refl _ m).update (by simp) 1, prefixIn_whileDone off (by simp)⟩

theorem branch_on (room : 256 < w.hi) (hk : k < w.hi) (hn : n ≤ k)
    (idx : m 20 = (k : ℤ)) (unit : m 23 = 1) (count : m 22 = (n : ℤ))
    (yes : 0 < m 27) (wide : bits (m 27) ≤ (w.env 0).width) :
    Runs w branch m 9 branchRegs
      (fun s => s 22 = ((n+1 : ℕ) : ℤ) ∧ s 28 = (k : ℤ) ∧ s 27 = 0) := by
  obtain ⟨s,l,path,hl,⟨num,start,zero⟩,fr,pre⟩ := renew_run room hk hn idx unit count
  have ctrl : ctl ∈ branchRegs := by simp [branchRegs]
  have on : 0 < m (r[27] : Fin 256).val := yes
  have hz : s.update ctl 1 27 = 0 := by simp [Finsupp.update_apply, show ctl = 256 from rfl, zero]
  obtain ⟨v,t,tail,ht,hv,fr',pre'⟩ := (branch_off room hz).mono
    (show ({ctl} : Finset ℕ) ⊆ branchRegs by simpa using ctrl) le_rfl
    (next := fun z => z 22 = ((n+1 : ℕ) : ℤ) ∧ z 28 = (k : ℤ) ∧ z 27 = 0) (by
      intro z fz h
      have eq (i : ℕ) (hi : i ≠ 256) : z i = s i := by
        rw [fz _ (by simp [show ctl = 256 from rfl, hi])]
        simp [Finsupp.update_apply, show ctl = 256 from rfl, hi]
      exact ⟨(eq _ (by decide)).trans num, (eq _ (by decide)).trans start, h⟩)
  exact ⟨v, _, Steps.whileMore on room wide path tail, by omega, hv,
    (fr.update ctrl 1).trans fr', prefixIn_whileMore on ctrl path pre pre'⟩

end CVPRelease.Groups
