import ExactCVP.ReleaseColdCachePlaced

/-! # Uniqueness of the dynamic Gram entry -/
namespace CVPRelease.ColdCache

open LinftySVP.Algorithm (bits addressBits Memory State Program run WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Spec (Basis cvpBits)
open GramScale (columns rhs)
open Edge (ExactRun RowAt TableAt)

open LinftySVP.Algorithm (Instr step run_one run_add deterministicState step_deterministic)
variable {f m n p q w : ℕ} {B : Basis m n} {t : Fin m → ℚ}
  {P : Program} {x y z a b : State}
variable {j : ℕ}

/-- Every internal back edge of the full routine lands after its
five-instruction register save. This includes untaken jump targets. -/
theorem gram_jump {pc r dest : ℕ} (hit : FasterSVP.RAM.Instr.jmpPos r dest ∈ CacheRAM.fullProgram pc) :
    pc < dest := by
  change FasterSVP.RAM.Instr.jmpPos r dest ∈ fragment ctl
    (.seq (.seq (lowered (block CacheRAM.preserveOps))
      (.seq (lowered GramRAM.fullText) (lowered (block CacheRAM.restoreOps))))
      (lowered CacheRAM.text)) pc at hit
  rw [LinftySVP.Algorithm.Structured.fragment_seq, List.mem_append,
    LinftySVP.Algorithm.Structured.fragment_seq, List.mem_append] at hit
  rcases hit with (head | body) | tail
  · change FasterSVP.RAM.Instr.jmpPos r dest ∈
      [FasterSVP.RAM.Instr.const 224 1, .mul 225 210 224, .mul 226 211 224,
      .mul 227 212 224, .mul 228 216 224] at head
    simp at head
  · have lo : pc+5 ≤ dest := (BatchSetup.jump_range _ _ _ _ body).1
    omega
  · have lo : pc+94 ≤ dest := (BatchSetup.jump_range _ _ _ _ tail).1
    omega

theorem gram_later {k : ℕ} (d : Stages P x a b y f w B t)
    (hk : k < CacheRAM.fullTicks m n) (hz : z ∈ (run P (k+1) a).support) :
    a.pc < z.pc := by
  rw [run_add, PMF.mem_support_bind_iff] at hz
  obtain ⟨v, hv, stepZ⟩ := hz
  have lo := (Decode.confined d.gram.exactPath.steps d.first.live d.site hk hv).1
  obtain ⟨i, mem, fetch⟩ := MatVec.fetch_local d.gram.exactPath rfl d.first.live d.site k hk v hv
  have ok := QueryRAM.fragment_ordinary _ _ CacheRAM.full_clean i mem
  have path : step P v = PMF.pure (deterministicState v i) := by
    apply step_deterministic P v i (d.gram.live_at hk.le hv) fetch
    · rintro rfl; cases ok
    · rintro _ rfl; cases ok
  rw [run_one, path, PMF.mem_support_pure_iff] at stepZ
  subst z
  cases i <;> first | exact Nat.lt_succ_of_le lo | cases ok
  change a.pc < (if 0 < _ then _ else v.pc + 1)
  split
  · exact gram_jump mem
  · exact Nat.lt_succ_of_le lo

/-- A visit to the call site occurs precisely after the scans and the
descriptor setup. The equivalence covers every supported prefix, including
the return state. -/
theorem Execution.once (h : Execution P x y p q f w B t)
    (here : At P x.pc (program x.pc)) (hj : j ≤ ticks m n)
    (hz : z ∈ (run P j x).support) :
    z.pc = x.pc + 64 ↔ j = packTicks m n + 10 := by
  obtain ⟨a, b, d⟩ := h.calls
  have live : x.halted = false :=
    h.live_at (Nat.zero_le _) (show x ∈ (run P 0 x).support from (PMF.mem_support_pure_iff _ _).mpr rfl)
  obtain ⟨first, _, tail⟩ := placement here
  rcases lt_trichotomy j (packTicks m n + 10) with early | atCall | later
  · have bound : z.pc < x.pc+64 :=
      (Decode.confined d.first.exactPath.steps live first early hz).2
    omega
  · rw [atCall, d.first.deterministic, PMF.mem_support_pure_iff] at hz
    exact iff_of_true (hz ▸ d.first.next) atCall
  · obtain ⟨k, eq⟩ := Nat.exists_eq_add_of_le later.le
    rw [eq, run_add, d.first.deterministic, PMF.pure_bind] at hz
    have start := d.first.next
    have stop := d.gram.next
    have greater : a.pc < z.pc := by
      by_cases mid : k ≤ CacheRAM.fullTicks m n
      · cases k with
        | zero => omega
        | succ k => exact gram_later d mid hz
      obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le mid)
      rw [hl, run_add, d.gram.deterministic, PMF.pure_bind] at hz
      have endp : At P b.pc (GramRAM.code close b.pc) := by rw [stop, start]; exact tail
      unfold ticks at hj
      rcases lt_or_eq_of_le (show l ≤ 12 by omega) with before | done
      · have low := (Decode.confined d.last.exactPath.steps d.gram.live endp before hz).1
        omega
      · rw [done, d.last.deterministic, PMF.mem_support_pure_iff] at hz
        rw [hz, d.last.next, stop]
        omega
    omega

theorem Execution.inside (h : Execution P x y p q f w B t)
    (here : At P x.pc (program x.pc)) (hj : j < ticks m n)
    (hz : z ∈ (run P j x).support) : x.pc ≤ z.pc ∧ z.pc < x.pc + 239 :=
  Decode.confined h.exactPath.steps
    (h.live_at (Nat.zero_le _) (show x ∈ (run P 0 x).support from
      (PMF.mem_support_pure_iff _ _).mpr rfl)) here hj hz

#print axioms gram_jump
#print axioms gram_later
#print axioms Execution.once
#print axioms Execution.inside
end CVPRelease.ColdCache
