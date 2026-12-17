import ExactCVP.ReleaseParityKeysMemory

/-! # One occurrence at the last address of an arbitrarily large dictionary -/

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

namespace Test

def negative (n : ℕ) : Spec.Coeff n := fun _ => -1

theorem max_key (n : ℕ) : key (negative n) = (2 : ℤ)^n - 1 := by
  rw [key, suffix, List.drop_zero]
  unfold negative
  rw [List.ofFn_const]
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    rw [List.replicate_succ, encode, ih, pow_succ]
    omega

theorem max_offset (n : ℕ) (i : Fin [negative n].length) :
    keys [negative n] i = 2^n-1 := by
  have row : [negative n].get i = negative n := List.mem_singleton.mp (List.get_mem ..)
  rw [keys, row, max_key, show (2 : ℤ)^n = ((2^n : ℕ) : ℤ) by simp]
  omega

/-- A single candidate generates one key and one winner. The final stamp
can be arbitrarily far from the start of the dictionary. Every lower offset
in all three tables is unchanged, even at intermediate ticks. -/
theorem sparse_placed {n p : ℕ} {s : CPU} {P : Prog}
    (score : Fin [negative n].length → ℤ) (high : 256 < p)
    (h : Input p (adjacent p 1 n) [negative n] score s.mem)
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) :
    let B := adjacent p 1 n
    let w := dataWidth s.mem p B 1 n
    ∃ z k, Placed (window p 1 n w) p B [negative n] score (s.pc+109) P s z k ∧
      k ≤ 10*n+107 ∧ z.mem B.keys = (2 : ℤ)^n-1 ∧ WinnerRAM.readout B z.mem = [0] ∧
      z.mem (B.last+(2^n-1)) = 1 ∧ z.mem (B.winner+(2^n-1)) = 0 ∧
      z.mem (B.best+(2^n-1)) = score ⟨0, by simp⟩ ∧
      ∀ i ≤ k, ∀ y ∈ (execute P i s).support, ∀ j < 2^n-1,
        y.mem (B.last+j) = s.mem (B.last+j) ∧ y.mem (B.winner+j) = s.mem (B.winner+j) ∧
        y.mem (B.best+j) = s.mem (B.best+j) := by
  obtain ⟨hx, hs⟩ := h.widths le_rfl
  obtain ⟨z, k, r, _, _⟩ := adjacent_placed (xs := [negative n]) (s := s) high h hx hs live code
  let i : Fin [negative n].length := ⟨0, by simp⟩
  have bound := r.path.bound
  rw [rate, List.length_singleton] at bound
  have packed := (r.result.key_at i).trans (max_key n)
  have view := r.result.view
  have ids : Winners.ids (keys [negative n]) score = [i] := by
    simp [Winners.ids, Winners.pairs, List.finRange_succ, Winners.scan, Winners.visit,
      Winners.pick, Winners.initial, Winners.revise, Winners.fresh, i]
  rw [ids] at view
  obtain ⟨d, _, _, last, winner, best⟩ := r.result.ready.dict.lookup i
  have uniq (q : Fin [negative n].length) : q = i := by
    apply Fin.ext
    change q.val = 0
    have hq : q.val < 1 := q.isLt
    omega
  rw [max_offset, uniq d.last] at last
  rw [max_offset, uniq d.winner] at winner best
  refine ⟨z, k, r, by omega, packed, view, last, winner, best, ?_⟩
  intro l hl y hy j hj
  apply (r.every l hl y hy).saved.absent j (by omega)
  intro q
  rw [max_offset]
  omega

#print axioms max_key
#print axioms max_offset
#print axioms sparse_placed

end Test

end CVPRelease.ParityKeys
