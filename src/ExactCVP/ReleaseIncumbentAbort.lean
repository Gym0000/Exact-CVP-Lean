import ExactCVP.ReleaseIncumbentRun

/-! # Exact three-tick abort, including addresses and instruction charges -/

namespace CVPRelease.Incumbent

open CVP.Checks.AVW.Minimum (Coord)
open CVP.Checks.AVW.Vectors (TripleIndex)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)

variable {a b c d T X Y Z w : ℕ} {W : Window} {m u : Memory}
    {J : Split.IntInput a b c d} {g : Split.BlockId a b c T}
    {p : TripleIndex a b c} {q : Option (TripleIndex a b c)} {o : Option (Coord T)}

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {H : Program} {s t : State} {L : ℕ}

def abortTime (pc : ℕ) := 31 + VerifyBlock.bitCount (pc+3) + VerifyBlock.bitCount (pc+75)

/-- Only a test, a constant and a jump execute. In particular there are
no addresses in the candidate or incumbent data ranges on this path. -/
theorem abort_placed (room : 256 < W.hi) (flag : s.mem 250 = 0)
    (live : s.halted = false) (here : At H s.pc (code s.pc)) (limit : s.pc + 75 ≤ L) :
    ∃ z, Return W L H s z 75 3 {256} ∧ PrefixIn text s.mem 3 {256} ∧
      z.mem = s.mem.update 256 1 ∧ z.time = s.time + abortTime s.pc ∧
      ∀ j < 3, ∀ v ∈ (run H j s).support,
        v.pc = s.pc+j ∧ Chunks.indirect v.mem H[v.pc]? = none ∧
        H[v.pc]?.map (memoryAddresses v.mem) = some [if j = 0 then 250 else 256] := by
  have head : H[s.pc]? = some (.jmpPos 250 (s.pc+3)) := here 0 (by rw [code_length]; decide)
  let x := testState 250 (s.pc+3) s
  have px : x.pc = s.pc+1 := by simp [x, testState_pc, flag]
  have c : H[x.pc]? = some (.const 256 1) := by
    rw [px]
    exact here 1 (by rw [code_length]; decide)
  let y := constState x 256 1
  have py : y.pc = s.pc+2 := congrArg Nat.succ px
  have jump : H[y.pc]? = some (.jmpPos 256 (s.pc+75)) := by
    rw [py]
    exact here 2 (by rw [code_length]; decide)
  let last := testState 256 (s.pc+75) y
  have first : run H 1 s = PMF.pure x := test_run live head
  have two : run H (1+1) s = PMF.pure y := by
    rw [run_add, first, PMF.pure_bind, run_one, step_const H x 256 1 rfl c]
  have three : run H (1+1+1) s = PMF.pure last := by
    rw [run_add, two, PMF.pure_bind, test_run rfl jump]
  have ctrl : y.mem 256 = 1 := by change (s.mem.update 256 1) 256 = 1; simp
  have clock : last.time = s.time + abortTime s.pc := by
    change s.time + (9 + addressBits (s.pc+3) + bits (s.mem 250)) + 11 +
      (10 + addressBits (s.pc+75) + bits (y.mem 256)) = _
    rw [flag, ctrl, abortTime, VerifyBlock.bitCount_eq, VerifyBlock.bitCount_eq]
    change s.time + (9 + addressBits (s.pc+3) + 0) + 11 +
      (10 + addressBits (s.pc+75) + 1) = _
    omega
  have path := abort_exact room flag
  obtain ⟨z,ret,mem⟩ := place path live here limit
  have same : last = z := (PMF.mem_support_pure_iff ..).mp (by
    rw [← ret.span.run, show run H 3 s = PMF.pure last from three, PMF.mem_support_pure_iff])
  refine ⟨z,ret,path.writes,mem,same ▸ clock,?_⟩
  intro j hj v hv
  interval_cases j
  · obtain rfl : v = s := (PMF.mem_support_pure_iff ..).mp hv
    rw [head]
    exact ⟨rfl,rfl,rfl⟩
  · rw [first, PMF.mem_support_pure_iff] at hv
    subst v
    rw [c]
    exact ⟨px,rfl,rfl⟩
  · change v ∈ (run H (1+1) s).support at hv
    rw [two, PMF.mem_support_pure_iff] at hv
    subst v
    rw [jump]
    exact ⟨py,rfl,rfl⟩

/-- No other physical input is required in the double-empty case. -/
theorem both_missing (J : Split.IntInput a b c d) (ht : 0 < T) (g : Split.BlockId a b c T)
    (room : 256 < W.hi) (flag : m 250 = 0) (empty : m 141 = 0) :
    Runs W text m 3 {256} (fun u =>
      u = m.update 256 1 ∧ Cached J (Split.prefer J.cost none ((J.search ht).candidate g none)) u ∧
      BlockABI.Result (N := T) u none ∧
      ∀ i, i ≠ 256 → u i = m i) := by
  have path := abort_exact room flag
  exact path.runs ⟨rfl,(path.frame 141 (by decide)).trans empty,
    (path.frame 250 (by decide)).trans flag,fun i hi => path.frame i (by simpa)⟩

#print axioms abortTime
#print axioms abort_placed
#print axioms both_missing

end CVPRelease.Incumbent
