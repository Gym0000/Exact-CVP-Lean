import ExactCVP.ReleaseParityKeysCost

/-! # Empty input and zero-dimensional parity -/

namespace CVPRelease.ParityKeys

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open StableLast (Area)
open Edge (RowAt TableAt Fits FitsTable ExactRun Log loopLog loopLog_length Observed)
open ScoreRAM (Traced)
open WinnerRAM (Bases)
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, bits → bitCount,
  addressBits → addrBits, run → execute
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → opWrite

variable {W : Window} {B : Bases} {m n p : ℕ} {s : Mem}

/-- Empty input takes at most 24 instructions for both fragments together.
No high memory address is written at any prefix. -/
theorem empty_run (lay : Layout W p B 0 n) (args : WinnerRAM.Args s B 0)
    (dim : s 202 = (n : ℤ)) (base : s 217 = (p : ℤ))
    (A : Spec.Basis m n) (t : Fin m → ℚ) :
    Runs W text s 24 (insert 220 (Edge.controlWrites ∪ WinnerRAM.regs)) (fun v =>
      Selected s p B A t [] v ∧ v 220 = 0 ∧ WinnerRAM.readout B v = [] ∧
      ∀ a, 256 < a → v a = s a) := by
  have input : Input p B [] (WinnerClient.score A t []) s :=
    ⟨args, dim, base, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have path := clean_run lay input (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  have nil : Winners.ids (keys ([] : List (Spec.Coeff n))) (WinnerClient.score A t []) = [] := rfl
  have sub : writes B [] (WinnerClient.score A t []) ⊆
      insert 220 (Edge.controlWrites ∪ WinnerRAM.regs) := by
    intro j hj
    simp only [writes, nil, packWrites, WinnerRAM.writes, WinnerRAM.touched, WinnerRAM.mem_used,
      WinnerRAM.mem_output, Finset.mem_insert, Finset.mem_union, mem_rg, List.length_nil] at hj ⊢
    rcases hj with (ctrl | slot) | regs | ((⟨i,_⟩ | ⟨i,_⟩) | ⟨i,_⟩) | count | aux | slot
    · exact .inr (.inl ctrl)
    · omega
    · exact .inr (.inr regs)
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · exact .inl count
    · exact .inr (.inr (Finset.mem_union_right _ aux))
    · omega
  apply path.mono sub (by rw [rate]; simp)
  intro v fr r
  have count := r.result.count
  have view := r.result.view
  rw [nil] at count view
  refine ⟨r, by simpa using count, view, fun j hj => fr.mono sub _ ?_⟩
  rw [Finset.mem_insert, Finset.mem_union, Edge.mem_controlWrites, WinnerRAM.mem_regs]
  omega

theorem zero_key (x : Spec.Coeff 0) : key x = 0 := by
  have h := key_range x
  rw [pow_zero] at h
  omega

/-- In dimension zero the last ID is u-1 and the tie winner is ID zero,
even when the target has nonzero coordinates. -/
theorem zero_pairs (A : Spec.Basis m 0) (t : Fin m → ℚ) (xs : List (Spec.Coeff 0))
    (ne : xs ≠ []) : CleanList.selectIds A t xs = [(xs.length-1, 0)] := by
  have pos := List.length_pos_of_ne_nil ne
  let first : Fin xs.length := ⟨0, pos⟩
  let last : Fin xs.length := ⟨xs.length-1, by omega⟩
  have zero (i : Fin xs.length) : keys xs i = 0 := by simp [keys, zero_key]
  have img : Finset.univ.image (keys xs) = {0} := by
    ext j
    rw [Finset.mem_image, Finset.mem_singleton]
    exact ⟨fun ⟨i, _, e⟩ => e.symm.trans (zero i), fun e => ⟨first, Finset.mem_univ _, (zero _).trans e.symm⟩⟩
  have len := WinnerOrder.length_pairs (keys xs) (WinnerClient.score A t xs)
  rw [img, Finset.card_singleton] at len
  have pair : (last, first) ∈ Winners.pairs (keys xs) (WinnerClient.score A t xs) := by
    refine (WinnerOrder.mem_iff ..).mpr ⟨(zero _).trans (zero _).symm, fun i _ => ?_⟩
    have eq : xs.get first = xs.get i := funext fun j => Fin.elim0 j
    refine ⟨Fin.le_iff_val_le_val.mpr (by dsimp [last]; omega), ?_, fun _ => Nat.zero_le _⟩
    unfold WinnerClient.score
    rw [eq]
  obtain ⟨q, eq⟩ := List.length_eq_one_iff.mp len
  rw [eq, List.mem_singleton] at pair
  rw [← pairs_eq, eq, ← pair]
  rfl

theorem zero_stride (A : Spec.Basis m 0) (t : Fin m → ℚ) (xs : List (Spec.Coeff 0))
    (ne : xs ≠ []) (lay : Layout W p B xs.length 0)
    (h : Input p B xs (WinnerClient.score A t xs) s) (hs : Fits W.width (WinnerClient.score A t xs)) :
    Runs W text s (83*xs.length+24) (writes B xs (WinnerClient.score A t xs)) (fun v =>
      Selected s p B A t xs v ∧ v 220 = 1 ∧ WinnerRAM.readout B v = [0] ∧
      readPairs B v = [(xs.length-1, 0)] ∧ ∀ i : Fin xs.length, v (B.keys+i.val) = 0) := by
  apply (clean_run lay h (fun _ j => Fin.elim0 j) hs).mono (Finset.Subset.refl _) (by rw [rate]; omega)
  intro v _ r
  have count := r.count
  have view := r.view
  rw [zero_pairs A t xs ne] at count view
  exact ⟨r, count, view, r.pairs.trans (zero_pairs A t xs ne), fun i =>
    (r.result.key_at i).trans (zero_key _)⟩

#print axioms empty_run
#print axioms zero_key
#print axioms zero_pairs
#print axioms zero_stride

end CVPRelease.ParityKeys
