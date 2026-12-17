import ExactCVP.ReleaseClipRAMCode

/-! # Zero-fill with a physical access log, from arbitrary previous contents -/

namespace CVPRelease.ClipRAM

open LinftySVP.Algorithm (bits addressBits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun)

open Chunks (blockLog indirect)
open Edge (Observed Log loopLog)
open ScoreRAM (Traced)

variable {W : Window} {s : Memory} {d l k : ℕ} {len dest : Fin 256}

def storeLog (d : ℕ) (i : Fin l) : Log :=
  [none, none, some (.write (d+i.val) 0)]

def zeroLog (d l : ℕ) : Log :=
  [none, none, none, none] ++ loopLog (storeLog d) l le_rfl

structure Filling (d l k : ℕ) (s : Memory) : Prop where
  one : s 20 = 1
  count : s 21 = (k : ℤ)
  base : s 22 = (d : ℤ)
  zero : s 23 = 0
  tail : ∀ i : Fin l, k ≤ i.val → s (d+i.val) = 0

theorem Filling.control (high : 258 ≤ d) (h : Filling d l k s) :
    Filling d l k (s.update ctl 1) := by
  refine ⟨?_, ?_, ?_, ?_, fun i hi => ?_⟩
  all_goals simp [show ctl = 256 from rfl, Finsupp.update_apply, h.one, h.count, h.base, h.zero]
  rw [ite_eq_right (by omega)]
  exact h.tail i hi

theorem zero_init (high : 258 ≤ d) (last : d+l ≤ W.hi)
    (hl : 210 ≤ len.val) (hd : 210 ≤ dest.val)
    (count : s len.val = (l : ℤ)) (ptr : s dest.val = (d : ℤ)) :
    ∃ a, Traced W (block (zeroInit len dest)) s a 4 (zeroWrites d l)
      [none,none,none,none] ∧ Filling d l l a := by
  have wl : addressBits l ≤ (W.env 0).width := address_word (i := l) (by omega)
  have wd : addressBits d ≤ (W.env 0).width := address_word (i := d) (by omega)
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have zero : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have nl : len.val ≠ 20 := by omega
  have nd : dest.val ≠ 20 := by omega
  have ne : dest.val ≠ 21 := by omega
  have safe : safeBlock W (zeroInit len dest) s := by
    simp [zeroInit, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, nl, nd, ne, count, ptr, wl, wd, one, zero]
    omega
  have wr : writesIn (zeroWrites d l) (zeroInit len dest) s := by
    simp [zeroInit, writesIn, Named.Op.lower, writeAddress, mem_zero]
  refine ⟨_, ⟨ExactRun.ofBlock _ safe wr, rfl, ?_⟩, ?_, ?_, ?_, ?_, fun i _ => by omega⟩
  · apply Observed.ops _ (by simp [zeroInit, Named.Op.lower])
    simp [zeroInit, blockLog, Named.Op.lower, instruction, indirect]
  all_goals simp [zeroInit, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    nl, nd, ne, count, ptr]

theorem zero_step (high : 258 ≤ d) (last : d+l ≤ W.hi)
    (i : Fin l) (h : Filling d l (i.val+1) s) :
    ∃ a, Traced W (block zeroStep) s a 3 (zeroWrites d l) (storeLog d i) ∧
      Filling d l i.val a := by
  have wd : addressBits d ≤ (W.env 0).width := address_word (i := d) (by omega)
  have wi : addressBits i.val ≤ (W.env 0).width := address_word (i := i.val) (by omega)
  have wk : bits ((i.val : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have wa : bits ((d : ℤ)+i.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have zero : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have eff : ((d : ℤ)+i.val).toNat = d+i.val := by omega
  have safe : safeBlock W zeroStep s := by
    simp [zeroStep, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, h.count, h.one, h.base, h.zero, eff,
      wd, wi, wk, wa, one, zero]
    omega
  have wr : writesIn (insert (d+i.val) Edge.edgeWrites) zeroStep s := by
    simp [zeroStep, writesIn, Named.Op.lower, writeAddress, eval, Finsupp.update_apply,
      h.one, h.count, h.base, eff, Edge.mem_edgeWrites]
  have path := ExactRun.ofBlock zeroStep safe wr
  have sub : insert (d+i.val) Edge.edgeWrites ⊆ zeroWrites d l :=
    Finset.insert_subset (Finset.mem_union_right _ (mem_rg.mpr ⟨Nat.le_add_right .., by omega⟩))
      Finset.subset_union_left
  refine ⟨_, ⟨path.enlarge sub, rfl, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · apply Observed.ops _ (by simp [zeroStep, Named.Op.lower])
    simp [zeroStep, storeLog, blockLog, Named.Op.lower, instruction, eval, indirect,
      Finsupp.update_apply, h.count, h.one, h.base, h.zero, eff]
  · simp [zeroStep, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, h.one, h.count,
      h.base, eff, show 20 ≠ d+i.val by omega]
  · simp [zeroStep, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, h.one, h.count,
      h.base, eff, show 21 ≠ d+i.val by omega]
  · simp [zeroStep, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, h.one, h.count,
      h.base, eff, show 22 ≠ d+i.val by omega]
  · simp [zeroStep, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, h.one, h.count,
      h.base, eff, h.zero, show 23 ≠ d+i.val by omega]
  · intro j hj
    rcases eq_or_lt_of_le hj with eq | lt
    · obtain rfl := Fin.ext eq
      simp [zeroStep, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, h.one, h.count,
        h.base, eff, h.zero]
    · exact (path.frame _ (by rw [Finset.mem_insert, Edge.mem_edgeWrites]; omega)).trans
        (h.tail j lt)

theorem zero_exact (high : 258 ≤ d) (last : d+l ≤ W.hi)
    (hl : 210 ≤ len.val) (hd : 210 ≤ dest.val)
    (count : s len.val = (l : ℤ)) (ptr : s dest.val = (d : ℤ)) :
    ∃ a, Traced W (zeroText len dest) s a (zeroTicks l) (zeroWrites d l) (zeroLog d l) ∧
      RowAt a d (0 : Fin l → ℤ) := by
  obtain ⟨a, init, first⟩ := zero_init high last hl hd count ptr
  have room : ctl < W.hi := by change 256 < _; omega
  have ctrl : ctl ∈ zeroWrites d l := Finset.mem_union_left _ (by decide)
  obtain ⟨b, loop, done, _⟩ := Traced.countdown (reg := 21) (I := Filling d l)
    (f := storeLog d) (k := 3) room ctrl (by omega) (fun _ => rfl)
    (fun _ _ h => h.count) (fun _ _ h => h.control high)
    (fun i _ h => zero_step high last i h) first
  exact ⟨b, init.seq loop, fun i => done.tail i (Nat.zero_le _)⟩

#print axioms zero_exact
#print axioms Filling.control
#print axioms zero_init
#print axioms zero_step

end CVPRelease.ClipRAM
