import ExactCVP.ReleaseVarianceRAMLayout

/-! # Storing one pair at its forward index -/

namespace CVPRelease.VarianceRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits tapeBound)
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)


variable {k H p ptr : ℕ} {W : Window} {m : Memory} {a : Bases}

theorem dest_run (l : Layout W a k H p) (i : Fin k)
    (idx : m 211 = (i.val : ℤ)) (base : m 252 = (a.qs : ℤ)) :
    Runs W (block destOps) m 5 {22, 24, 25} (fun u =>
      u 24 = ((a.qs+2*i.val : ℕ) : ℤ) ∧ u 25 = ((a.qs+2*i.val+1 : ℕ) : ℤ) ∧ u 22 = 0) := by
  refine Runs.block destOps ?_ ?_ ⟨?_, ?_, ?_⟩
  · have room := l.room
    have top := l.pair i
    have b := address_word (w := W) (show a.qs ≤ W.hi by omega)
    have c := address_word (w := W) (show i.val ≤ W.hi by omega)
    have d := address_word (w := W) (show i.val+i.val ≤ W.hi by omega)
    have dst := address_word (w := W) (show a.qs+(i.val+i.val) ≤ W.hi by omega)
    have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
    simp at b c d dst
    simp [destOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, idx, base]
    omega
  · simp [destOps, writesIn, Named.Op.lower, writeAddress]
  all_goals simp [destOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, idx, base, two_mul]

theorem putNum_run (hi : 256 < ptr) (top : ptr < W.hi) (addr : m 24 = (ptr : ℤ))
    (zero : m 22 = 0) (word : bits (m 20) ≤ (W.env 0).width) :
    Runs W (block putNum) m 2 {ptr, 20} (fun u => u ptr = m 20 ∧ u 20 = m 20) := by
  have ne : ∀ {j : ℕ}, j ≤ 256 → j ≠ ptr := by intros; omega
  have ne' : ptr ≠ 20 := by omega
  refine Runs.block putNum ?_ ?_ ⟨?_, ?_⟩
  · have b := CenterRAM.addrWord top.le
    simp (disch := decide) [putNum, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, addr, ne, zero]
    omega
  · simp [putNum, writesIn, Named.Op.lower, writeAddress, addr]
  · simp [putNum, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, addr, ne']
  · simp (disch := decide) [putNum, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      addr, ne, zero]

theorem putDen_run (hi : 256 < ptr) (top : ptr < W.hi) (addr : m 25 = (ptr : ℤ))
    (zero : m 22 = 0) (word : bits (m 21) ≤ (W.env 0).width) :
    Runs W (block putDen) m 2 {ptr, 23} (fun u => u ptr = m 21 ∧ u 23 = m 21) := by
  have ne : ∀ {j : ℕ}, j ≤ 256 → j ≠ ptr := by intros; omega
  have ne' : ptr ≠ 23 := by omega
  refine Runs.block putDen ?_ ?_ ⟨?_, ?_⟩
  · have b := CenterRAM.addrWord top.le
    simp (disch := decide) [putDen, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, addr, ne, zero]
    omega
  · simp [putDen, writesIn, Named.Op.lower, writeAddress, addr]
  · simp [putDen, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, addr, ne']
  · simp (disch := decide) [putDen, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      addr, ne, zero]

structure Saved (ptr : ℕ) (q : ℚ) (m : Memory) : Prop where
  pair : WordsAt m ptr (qw q)
  num : m 20 = q.num
  den : m 23 = (q.den : ℤ)
  zero : m 22 = 0

def saveWrites (ptr : ℕ) := temps ∪ rg ptr 2

theorem save_run {q : ℚ} (l : Layout W a k H p) (i : Fin k)
    (idx : m 211 = (i.val : ℤ)) (base : m 252 = (a.qs : ℤ))
    (num : m 20 = q.num) (den : m 21 = (q.den : ℤ)) (fit : ratBits q ≤ rawWidth H) :
    Runs W save m 9 (saveWrites (a.qs+2*i.val)) (Saved (a.qs+2*i.val) q) := by
  let dst := a.qs+2*i.val
  have hi : 256 < dst := l.qsHigh.trans_le (Nat.le_add_right ..)
  have top : dst+1 < W.hi := l.pair i
  have wide : rawWidth H ≤ (W.env 0).width := (Nat.le_add_right ..).trans l.raw
  obtain ⟨hn, hd⟩ := ScalarBounds.ratBits_le.mp fit
  have path := (dest_run l i idx base).seq (j := 2+2)
    (F := ({dst, 20} ∪ {dst+1, 23} : Finset ℕ)) (next := Saved dst q) (by
    rintro u f ⟨p0, p1, zero⟩
    have un := (f 20 (by decide)).trans num
    have ud := (f 21 (by decide)).trans den
    apply (putNum_run hi (by omega) p0 zero (by rw [un]; exact hn.trans wide)).seq
    rintro v g ⟨word, vn⟩
    have keep (j : ℕ) (hj : j ≤ 256) (ne : j ≠ 20) : v j = u j :=
      g j (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
    have vd := (keep 21 (by decide) (by decide)).trans ud
    have vz := (keep 22 (by decide) (by decide)).trans zero
    apply (putDen_run (by omega) top ((keep 25 (by decide) (by decide)).trans p1) vz
      (by rw [vd]; exact hd.trans wide)).result
    rintro s r ⟨last, sd⟩
    have kept (j : ℕ) (h1 : j ≠ dst+1) (h2 : j ≠ 23) : s j = v j :=
      r j (by simp [h1, h2])
    refine ⟨?_, (kept 20 (by omega) (by decide)).trans (vn.trans un), sd.trans vd,
      (kept 22 (by omega) (by decide)).trans vz⟩
    rw [qw, wordsAt_cons, wordsAt_cons]
    exact ⟨(kept dst (by omega) (by omega)).trans (word.trans un), last.trans vd, wordsAt_nil _ _⟩)
  apply path.mono _ le_rfl (fun _ _ out => out)
  intro j hj
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hj
  change j ∈ saveWrites dst
  rw [saveWrites, Finset.mem_union, mem_temps, mem_rg]
  omega

#print axioms save
#print axioms save_run

end CVPRelease.VarianceRAM
