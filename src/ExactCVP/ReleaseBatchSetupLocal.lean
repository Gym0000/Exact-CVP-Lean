import ExactCVP.ReleaseBatchSetupPrice

/-! No execution prefix fetches an instruction in the continuation. -/
namespace CVPRelease.BatchSetup

open LinftySVP.Algorithm (Memory State Program WellFormed run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis svpBits)
open MatVec (Mat)

variable {x free m r n w l b j t : ℕ} {e : ℤ} {X : Mat m r} {Q : Basis m r}
    {s u v : State} {H S : Program}

open LinftySVP.Algorithm (Instr run_add run_one step)
open LinftySVP.Algorithm.Structured (Stmt fragment fragment_seq fragment_ifPos fragment_whilePos)
open LinftySVP.Layered.Main (lowered ctl)

/-- Includes the destinations of transfers whose branch is not taken. -/
theorem jump_range (c : Stmt) (pc d z : ℕ)
    (mem : FasterSVP.RAM.Instr.jmpPos d z ∈ fragment ctl c pc) : pc ≤ z ∧ z ≤ pc + c.size := by
  induction c generalizing pc with
  | skip => simp [fragment, LinftySVP.Algorithm.Structured.locations] at mem
  | atom op =>
    cases op <;> simp [fragment, LinftySVP.Algorithm.Structured.locations,
      LinftySVP.Algorithm.Structured.Event.instruction,
      LinftySVP.Algorithm.Structured.Op.instruction] at mem
  | seq a b ha hb =>
    rw [fragment_seq, List.mem_append] at mem
    rw [Stmt.size]
    rcases mem with h | h
    · have := ha _ h
      omega
    · have := hb _ h
      omega
  | ifPos cond yes no hy hn =>
    rw [fragment_ifPos] at mem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      FasterSVP.RAM.Instr.jmpPos.injEq, reduceCtorEq, false_or] at mem
    rw [Stmt.size]
    rcases mem with ((h | h) | h) | h
    · omega
    · have := hn _ h
      omega
    · omega
    · have := hy _ h
      omega
  | whilePos cond body ih =>
    rw [fragment_whilePos] at mem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      FasterSVP.RAM.Instr.jmpPos.injEq, reduceCtorEq, false_or] at mem
    rw [Stmt.size]
    rcases mem with (h | h) | h
    · omega
    · have := ih _ h
      omega
    · omega

namespace Run
variable (h : Run H s u t x free n w e X Q)
include h

theorem exactPath : Edge.ExactRun (window free m r n (inputWidth e X) (svpBits Q).length)
    text s.mem u.mem t (writes free m r n (svpBits Q).length) :=
  ⟨h.steps, h.physical.frame, h.pre⟩

theorem live : s.halted = false :=
  h.physical.live_at (Nat.zero_le t) (show s ∈ (run H 0 s).support from (PMF.mem_support_pure_iff _ _).mpr rfl)

/-- Padding the same relocated fragment with halts makes every out-of-range fetch
incompatible with the deterministic returning path. -/
theorem inside (hj : j < t) (hv : v ∈ (run H j s).support) :
    s.pc ≤ v.pc ∧ v.pc < s.pc + 183 := by
  let host : Program := List.replicate s.pc .halt ++ program s.pc
  have isolated : At host s.pc (program s.pc) := by
    intro i _
    simp [host, List.getElem?_append_right]
  have localPC (i : ℕ) (lt : i < t) (y : State) (hy : y ∈ (run host i s).support) :
      s.pc ≤ y.pc ∧ y.pc < s.pc + 183 := by
    obtain ⟨op,mem,fetch⟩ := MatVec.fetch_local h.exactPath rfl h.live isolated i lt y hy
    constructor
    · by_contra! low
      have hh : host[y.pc]? = some .halt := by
        unfold host
        rw [List.getElem?_append_left (by simpa using low)]
        simp [low]
      have eq := Option.some.inj (fetch.symm.trans hh)
      subst op
      exact Bool.false_ne_true (QueryRAM.fragment_ordinary _ _ deterministic _ mem)
    · by_contra! high
      have none : host[y.pc]? = none := List.getElem?_eq_none (by simpa [host,length] using high)
      rw [fetch] at none
      contradiction
  have transfer (i : ℕ) (lt : i ≤ t) (y : State) (hy : y ∈ (run H i s).support) :
      y ∈ (run host i s).support := by
    induction i generalizing y with
    | zero => exact hy
    | succ i ih =>
      rw [run_add, PMF.mem_support_bind_iff] at hy ⊢
      obtain ⟨z,hz,stepH⟩ := hy
      have tz := ih (by omega) z hz
      obtain ⟨lo,up⟩ := localPC i lt z tz
      have offset : z.pc - s.pc < (program s.pc).length := by rw [length]; omega
      have fetch := (h.site _ offset).trans (isolated _ offset).symm
      rw [Nat.add_sub_of_le lo] at fetch
      have agree : step H z = step host z := by unfold step FasterSVP.RAM.step; rw [fetch]
      rw [run_one,agree] at stepH
      exact ⟨z,tz,by rw [run_one]; exact stepH⟩
  exact localPC j hj v (transfer j hj.le v hv)

theorem fetch (hj : j < t) (hv : v ∈ (run H j s).support) {op : Instr}
    (read : H[v.pc]? = some op) : op ∈ program s.pc := by
  obtain ⟨lo,up⟩ := h.inside hj hv
  have p := h.site (v.pc-s.pc) (by rw [length]; omega)
  rw [Nat.add_sub_of_le lo, read] at p
  exact List.mem_of_getElem? p.symm

end Run

#print axioms jump_range
#print axioms Run.inside
#print axioms Run.fetch

end CVPRelease.BatchSetup
