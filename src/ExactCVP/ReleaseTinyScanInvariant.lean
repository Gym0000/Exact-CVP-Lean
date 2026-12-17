import ExactCVP.ReleaseTinyScanLayout

/-! # The live registers and completed prefix -/

namespace CVPRelease.TinyScan

open LinftySVP.Algorithm (Memory bits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table Vec digits solve)
open Tiny (leafCount)
open ScoreRAM (Traced)
open Edge (RowAt TableAt ExactRun Observed Log)


variable {W : Window} {p : Ports} {n w a j : ℕ} {C : Table n} {b : Vec n}
  {s u y : Memory}

/-- Scratch available while the two kernels and their argument moves run. -/
def kernelLow := BackRAM.scratch ∪ DigitRAM.fixed ∪ ({211, 212} : Finset ℕ)
def kernel (p : Ports) (n a : ℕ) :=
  kernelLow ∪ rg p.free n ∪ rg (cursor p n a) n

theorem mem_kernel {x : ℕ} :
    x ∈ kernel p n a ↔ x ∈ kernelLow ∨ (p.free ≤ x ∧ x < base p n) ∨
      (cursor p n a ≤ x ∧ x < cursor p n (a+1)) := by
  simp only [kernel, Finset.mem_union, mem_rg, base, cursor_step, or_assoc]

theorem digit_sub : DigitRAM.writes p.free n ⊆ kernel p n a := by
  intro x hx
  simp only [DigitRAM.writes, Finset.mem_union] at hx
  simp only [kernel, kernelLow, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem back_sub : BackRAM.writes (ports p n a).out n ⊆ kernel p n a := by
  intro x hx
  simp only [BackRAM.writes, ports, Finset.mem_union] at hx
  simp only [kernel, kernelLow, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem moves_sub : ({211,212} : Finset ℕ) ⊆ kernel p n a :=
  (show ({211,212} : Finset ℕ) ⊆ kernelLow by decide).trans
    (Finset.subset_union_left.trans Finset.subset_union_left)

theorem kernel_sub (ha : a < leafCount n) : kernel p n a ⊆ writes p n := by
  intro x hx
  rw [mem_kernel] at hx
  rw [mem_writes]
  rcases hx with hx | hx
  · exact .inl ((show kernelLow ⊆ low by decide) hx)
  · have : cursor p n (a+1) ≤ stop p n := cursor_mono p n ha
    have : p.free + n ≤ cursor p n a := cursor_low ..
    have : base p n ≤ stop p n := cursor_low ..
    unfold base at *
    omega

def Rows (p : Ports) (C : Table n) (b : Vec n) (a : ℕ) (s : Memory) : Prop :=
  ∀ j < a, RowAt s (cursor p n j) (candidate C b j)

theorem Rows.extend (h : Rows p C b a s)
    (row : RowAt s (cursor p n a) (candidate C b a)) : Rows p C b (a+1) s := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
  · exact h i lt
  · exact row

theorem Rows.keep (h : Rows p C b a s) (l : Separate p n) (fr : SameOutside low s u) :
    Rows p C b a u := by
  intro j hj i
  have : p.free + n ≤ cursor p n j := cursor_low ..
  have := l.high
  exact (fr _ (by rw [mem_low]; omega)).trans (h j hj i)

theorem Input.keep (h : Input p C b s) (l : Separate p n)
    (fr : SameOutside (writes p n) s u) (off : u 216 = s 216) : Input p C b u := by
  have := l.high
  exact ⟨⟨(fr _ (by rw [mem_writes, mem_low]; omega)).trans h.args.rank,
    (fr _ (by rw [mem_writes, mem_low]; omega)).trans h.args.target, off.trans h.args.scratch,
    (fr _ (by rw [mem_writes, mem_low]; omega)).trans h.args.matrix⟩,
    matrix_keep l fr h.matrix, target_keep l fr h.target⟩

structure Ready (p : Ports) (C : Table n) (b : Vec n) (a : ℕ) (s : Memory) : Prop where
  input : Input p C b s
  rows : Rows p C b a s
  ordinal : s 31 = (a : ℤ)
  dest : s 214 = (cursor p n a : ℤ)
  stride : s 215 = 1
  flag : s 217 = 1
  first : s 219 = (base p n : ℤ)

theorem Ready.keep (h : Ready p C b a s) (l : Separate p n) (ha : a < leafCount n)
    (fr : SameOutside (kernel p n a) s u) : Ready p C b a u := by
  have := l.high
  have lower : p.free + n ≤ cursor p n a := cursor_low ..
  have same (x : ℕ) (lt : x ≤ 256) (free : x ∉ kernelLow) : u x = s x := by
    apply fr
    rw [mem_kernel]
    apply not_or.mpr
    refine ⟨free, ?_⟩
    omega
  refine ⟨h.input.keep l (fr.mono (kernel_sub ha)) (same 216 (by decide) (by decide)), ?_,
    (same 31 (by decide) (by decide)).trans h.ordinal,
    (same 214 (by decide) (by decide)).trans h.dest,
    (same 215 (by decide) (by decide)).trans h.stride,
    (same 217 (by decide) (by decide)).trans h.flag,
    (same 219 (by decide) (by decide)).trans h.first⟩
  intro j hj i
  have lo := cursor_low p n j
  have hi : cursor p n j + n ≤ cursor p n a := by
    rw [← cursor_step]
    exact cursor_mono p n hj
  have small : cursor p n j + i.val ∉ kernelLow := by
    intro mem
    have := (show kernelLow ⊆ low by decide) mem
    rw [mem_low] at this
    unfold base at lo
    omega
  exact (fr _ (by rw [mem_kernel]; exact not_or.mpr ⟨small, by omega⟩)).trans (h.rows j hj i)

/-- At zero the guard is seeded and the count register is arbitrary.
After each physical backsolve the full header and count are available. -/
structure Inv (p : Ports) (C : Table n) (b : Vec n) (a : ℕ) (s : Memory) : Prop where
  ready : Ready p C b a s
  guard : s 30 = if a = 0 then 1 else ((leafCount n - a : ℕ) : ℤ)
  after : 0 < a → s 220 = (leafCount n : ℤ) ∧ s 211 = (n : ℤ) ∧ s 212 = (p.matrix : ℤ)

theorem Inv.control (h : Inv p C b a s) (l : Separate p n) :
    Inv p C b a (s.update ctl 1) := by
  have fr := (SameOutside.refl ({256} : Finset ℕ) s).update (show ctl ∈ _ by decide) 1
  have lowFr := fr.mono (show ({256} : Finset ℕ) ⊆ low by decide)
  have r := h.ready
  refine ⟨⟨r.input.keep l (lowFr.mono low_sub) (fr 216 (by decide)), r.rows.keep l lowFr,
    (fr 31 (by decide)).trans r.ordinal, (fr 214 (by decide)).trans r.dest,
    (fr 215 (by decide)).trans r.stride, (fr 217 (by decide)).trans r.flag,
    (fr 219 (by decide)).trans r.first⟩, (fr 30 (by decide)).trans h.guard, ?_⟩
  intro ha
  obtain ⟨count, cut, mat⟩ := h.after ha
  exact ⟨(fr 220 (by decide)).trans count, (fr 211 (by decide)).trans cut,
    (fr 212 (by decide)).trans mat⟩

theorem Inv.on (h : Inv p C b a s) (ha : a < leafCount n) : 0 < s 30 := by
  rw [h.guard]
  split <;> omega

theorem Inv.off (h : Inv p C b (leafCount n) s) : s 30 = 0 := by
  rw [h.guard, ite_eq_right (MixedRadix.count_pos n).ne', Nat.sub_self, Int.natCast_zero]

theorem Inv.test_width (h : Inv p C b a s) (l : Layout W p n) :
    bits (s 30) ≤ (W.env 0).width := by
  rw [h.guard]
  split
  · exact address_word (i := 1) ((show 1 ≤ 256 by decide).trans l.room.le)
  · exact address_word ((Nat.sub_le ..).trans l.count)

#print axioms Ready.keep
#print axioms Inv.control
#print axioms Inv.test_width

end CVPRelease.TinyScan
