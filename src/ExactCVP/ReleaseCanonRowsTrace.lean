import ExactCVP.ReleaseCanonRowsCall

/-! # The actual DenomRAM call, including all register transfers -/

namespace CVPRelease.CanonRows

open LinftySVP.Algorithm (Memory State Program bits addressBits run)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagLayout (Bases Layout Header)
open GramCore (Data Column)
open Spec (Basis cvpBits)
open CVP.Parameters (Schedule)
open Edge (ExactRun)
open scoped RSA.Machine.Primitives

variable {a : Bases} {c : Schedule} {L m n w g f p d k : ℕ} {D : ℤ}
    {X : Data m n} {y : Column m} {A B : Basis m n} {t : Fin m → ℚ}
    {s u v z : Memory} {W : Window}

def setupWrites := slots ∪ argRegs
def finishWrites := outputs ∪ saved

theorem setup_mem {i : ℕ} : i ∈ setupWrites ↔
    216 ≤ i ∧ i ≤ 219 ∨ 210 ≤ i ∧ i ≤ 212 := by
  simp only [setupWrites, slots, argRegs, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem finish_mem {i : ℕ} : i ∈ finishWrites ↔
    221 ≤ i ∧ i ≤ 224 ∨ i = 21 ∨ 210 ≤ i ∧ i ≤ 212 := by
  simp only [finishWrites, outputs, saved, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem mem_writes {i : ℕ} : i ∈ writes f m n ↔
    (20 ≤ i ∧ i ≤ 23 ∨ 200 ≤ i ∧ i ≤ 203 ∨ i = 205 ∨ i = 206 ∨
     210 ≤ i ∧ i ≤ 212 ∨ 216 ≤ i ∧ i ≤ 224 ∨ i = 256) ∨
    f ≤ i ∧ i < zeros f m n := by
  simp only [writes, Finset.mem_union, mem_copy, DenomRAM.mem_writes, saved, slots, outputs,
    Finset.mem_insert, Finset.mem_singleton, zeros_eq, score]
  omega

theorem denom_layout (high : 257 < f) :
    DenomRAM.Layout (window f m n w) (f+2) (score f m n) (m*n+m) := by
  have cap := room f m n w
  rw [score_eq]
  refine ⟨by omega, by omega, by omega, by omega, Finset.disjoint_left.mpr ?_⟩
  intro i ha hb
  rw [mem_rg] at ha hb
  omega

variable {b r j : Memory}

structure Trace (f w : ℕ) (A : Basis m n) (t : Fin m → ℚ) (s b r j z : Memory) : Prop where
  copy : ExactRun (window f m n w) copyText s b (copyTicks m n) (copyWrites f m n)
  copied : Copied f A t b
  setup : ExactRun (window f m n w) setupText b r 8 setupWrites
  data : WordsAt r f (Input.fields A t)
  args : DenomRAM.Args (f+2) (score f m n) (m*n+m) r
  call : ExactRun (window f m n w) DenomRAM.denomText r j (DenomRAM.ticks (m*n+m))
    (DenomRAM.writes (score f m n) (m*n+m))
  written : DenomRAM.Written (f+2) (score f m n) (DenomRAM.pairs A t) j
  finish : ExactRun (window f m n w) finishText j z 8 finishWrites
  pointers : Pointers f m n z
  restored : ∀ i ∈ saved, z i = s i

theorem Trace.path (tr : Trace f w A t s b r j z) :
    ExactRun (window f m n w) text s z (ticks m n) (writes f m n) := by
  have first : setupWrites ⊆ writes f m n := by
    intro i hi
    rw [setup_mem] at hi
    rw [mem_writes]
    omega
  have last : finishWrites ⊆ writes f m n := by
    intro i hi
    rw [finish_mem] at hi
    rw [mem_writes]
    omega
  have middle : DenomRAM.writes (score f m n) (m*n+m) ⊆ writes f m n :=
    Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right
  exact (tr.copy.enlarge Finset.subset_union_left).seq
    ((tr.setup.enlarge first).seq ((tr.call.enlarge middle).seq (tr.finish.enlarge last)))

theorem setup_exact (h : Entry p d f w A t s)
    (fr : SameOutside (copyWrites f m n) s b) (out : Copied f A t b) :
    ∃ r, ExactRun (window f m n w) setupText b r 8 setupWrites ∧ Backup s r ∧
      WordsAt r f (Input.fields A t) ∧ DenomRAM.Args (f+2) (score f m n) (m*n+m) r := by
  have high := h.highFree
  have cap := room f m n w
  have same (i : ℕ) (hi : i ∈ saved) : b i = s i := by
    simp only [saved, Finset.mem_insert, Finset.mem_singleton] at hi
    exact copy_keep fr i (by omega) (by omega)
  have keep := copy_keep fr
  obtain ⟨u, save, back⟩ := save_exact (by omega)
    ((keep 255 (by omega) (by omega)).trans h.zero) same h.backup
  obtain ⟨r, args, call⟩ := args_exact (w := w) high
    ((save.frame 230 (by decide)).trans ((keep 230 (by omega) (by omega)).trans h.rows))
    ((save.frame 239 (by decide)).trans ((keep 239 (by omega) (by omega)).trans h.frontier))
    ((save.frame 205 (by decide)).trans out.area) ((save.frame 206 (by decide)).trans out.two)
    ((save.frame 202 (by decide)).trans out.vectorBase)
  have path : ExactRun (window f m n w) setupText b r 8 setupWrites :=
    (save.enlarge Finset.subset_union_left).seq (args.enlarge Finset.subset_union_right)
  refine ⟨r, path, back.keep ?_, fun i => (path.frame _ (by rw [setup_mem]; omega)).trans
    (out.fields i), call⟩
  intro i hi
  apply args.frame
  simp only [slots, argRegs, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
  omega

theorem finish_exact (h : Entry p d f w A t s)
    (back : Backup s j) (rows : j 230 = (m : ℤ)) (zero : j 255 = 0)
    (area : j 205 = ((m*n : ℕ) : ℤ)) (dst : j 212 = (score f m n : ℤ)) :
    ∃ z, ExactRun (window f m n w) finishText j z 8 finishWrites ∧ Pointers f m n z ∧
      ∀ i ∈ saved, z i = s i := by
  obtain ⟨u, publish, out⟩ := out_exact (w := w) h.highFree rows area zero dst
  have still : Backup s u := by
    apply back.keep
    intro i hi
    apply publish.frame
    simp only [slots, outputs, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    omega
  have cap := room f m n w
  have := h.highFree
  obtain ⟨z, last, restored⟩ := restore_exact (by omega)
    ((publish.frame 255 (by decide)).trans zero) still h.backup
  exact ⟨z, (publish.enlarge Finset.subset_union_left).seq (last.enlarge Finset.subset_union_right),
    ⟨(last.frame 221 (by decide)).trans out.matrix, (last.frame 222 (by decide)).trans out.rhs,
     (last.frame 223 (by decide)).trans out.zero, (last.frame 224 (by decide)).trans out.next⟩,
    restored⟩

theorem trace (h : Entry p d f w A t s) : ∃ b r j z, Trace f w A t s b r j z := by
  obtain ⟨b, copy, out⟩ := copy_exact h
  obtain ⟨r, setup, backup, data, args⟩ := setup_exact h copy.frame out
  obtain ⟨j, call, written⟩ := DenomRAM.denom_exact (denom_layout h.highFree)
    (DenomRAM.parsed_ready args (DenomRAM.parsed_tail data)) (env_payload f h.bound)
  have high := h.highFree
  have off := score_eq f m n
  have same (i : ℕ) (hi : i ∈ slots) : j i = r i := by
    apply call.frame
    simp only [slots, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [DenomRAM.mem_writes]
    omega
  have reg (i : ℕ) (hi : i = 230 ∨ i = 255 ∨ i = 205) : j i = b i :=
    (call.frame _ (by rw [DenomRAM.mem_writes]; omega)).trans
      (setup.frame _ (by rw [setup_mem]; omega))
  have keep := copy_keep copy.frame
  obtain ⟨z, finish, ptrs, restore⟩ := finish_exact h (backup.keep same)
    ((reg 230 (by omega)).trans ((keep 230 (by omega) (by omega)).trans h.rows))
    ((reg 255 (by omega)).trans ((keep 255 (by omega) (by omega)).trans h.zero))
    ((reg 205 (by omega)).trans out.area) written.input.dest
  exact ⟨b, r, j, z, copy, out, setup, data, args, call, written, finish, ptrs, restore⟩

#print axioms setup_exact
#print axioms finish_exact
#print axioms trace
#print axioms Trace.path

end CVPRelease.CanonRows
