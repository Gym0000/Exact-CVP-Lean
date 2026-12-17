import ExactCVP.ReleaseFreshSuffix

/-!
# Library certificates for the fixed compiler suffix

The emitted list and the library fragment coincide at every placement.
A window witnesses the finitely many operands on a given execution. It
is never a hypothesis on the caller's data or on the guest address space.
-/

namespace CVPRelease.Fresh

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVPRelease.Guest

/-- Lowering a block of atoms preserves the list order, at any absolute PC. -/
theorem block_fragment (ops : Ops) (pc : ℕ) :
    fragment ctl (lowered (block ops)) pc =
      ops.map (fun op => (op.lower bank 0).instruction) := by
  induction ops generalizing pc with
  | nil => rfl
  | cons op ops ih =>
    change fragment ctl (.seq (.atom (op.lower bank 0)) (lowered (block ops))) pc = _
    rw [fragment_seq, ih]
    rfl

/-- Lift a raw execution proof valid in every context into the library.
The same raw proof fixes the end memory and the write set at every prefix. -/
theorem runs_of_block {ops : Ops} {m u : Memory} {E : Finset ℕ}
    (det : ∀ op ∈ ops, ∀ r, op.lower bank 0 ≠ .fairBit r)
    (pre : PrefixIn (block ops) m ops.length E)
    (effect : ∀ (H : Program) (s : State), s.mem = m → s.halted = false →
      At H s.pc (fragment ctl (lowered (block ops)) s.pc) →
      ∃ t : State, run H ops.length s = PMF.pure t ∧ t.mem = u) :
    ∃ w, Runs w (block ops) m ops.length E (fun y => y = u) := by
  obtain ⟨w, safe⟩ := Address.block_window ops m det
  have steps := Steps.block ops safe
  let s : State := ⟨0, m, false, 0, 0⟩
  let H := fragment ctl (lowered (block ops)) 0
  have placed : At H s.pc (fragment ctl (lowered (block ops)) s.pc) := At.self H
  obtain ⟨t, ht, mt⟩ := effect H s rfl rfl placed
  obtain ⟨z, mz, _, _, path⟩ := steps s rfl
  have hz := (path H rfl placed _ le_rfl).run
  have support : z ∈ (run H ops.length s).support := by rw [hz, PMF.mem_support_pure_iff]
  have frame := (pre H s rfl rfl placed).frame _ le_rfl z support
  rw [ht, PMF.mem_support_pure_iff] at support
  subst z
  rw [mz] at frame
  exact ⟨w, _, _, steps, le_rfl, mz.symm.trans mt, frame, pre⟩

/-- Register operations of the direct destination, supplied writer and padding. -/
def suffixOps (d n : ℕ) : Ops :=
  let dst : Fin 256 := ⟨223, by decide⟩
  let base : Fin 256 := ⟨220, by decide⟩
  let scratch : Fin 256 := ⟨239, by decide⟩
  [.const dst (↑(2*d : ℕ)), .add dst base dst] ++ Address.writerOps ++
    List.replicate n (.const scratch 0)

def suffixText (d n : ℕ) : Text := block (suffixOps d n)

theorem suffix_length (d n : ℕ) : (suffixOps d n).length = 8 + n := by
  simp only [suffixOps, List.length_append, List.length_replicate]
  rfl

theorem suffix_fragment (pc d n : ℕ) :
    fragment ctl (lowered (suffixText d n)) pc =
      Compile.dest d ++ logWrite ++ List.replicate n Compile.nop := by
  rw [suffixText, block_fragment, suffixOps, List.map_append, List.map_replicate]
  rfl

theorem suffix_deterministic (d n : ℕ) :
    ∀ op ∈ suffixOps d n, ∀ r, op.lower bank 0 ≠ .fairBit r := by
  intro op hop r
  rw [suffixOps, List.mem_append] at hop
  rcases hop with head | pad
  · simp only [Address.writerOps, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at head
    rcases head with (rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl <;> intro h <;> cases h
  · obtain rfl := List.eq_of_mem_replicate pad
    intro h
    cases h

variable {F d : ℕ} {xs : List ℕ} {m : Memory} {v : ℤ}

/-- Both stores and all remaining writes are confined even before return. -/
theorem suffix_prefix (high : 257 ≤ F) (regs : Regs F xs.length m) (value : m 224 = v)
    (d n : ℕ) :
    PrefixIn (suffixText d (n+1)) m (8 + (n+1)) (suffixWrites F xs.length d) := by
  intro H s hm live pl
  rw [suffix_fragment] at pl
  subst m
  obtain ⟨_, result⟩ := suffix_exec pl live high regs value
  exact result.writes

/-- The deterministic part of either instruction has the same fixed text.
Its postcondition retains the input value, including a sampled zero. -/
theorem suffix_runs (high : 257 ≤ F) (regs : Regs F xs.length m) (value : m 224 = v)
    (d n : ℕ) :
    ∃ w, Runs w (suffixText d (n+1)) m (8 + (n+1)) (suffixWrites F xs.length d)
      (fun u => u = suffixMem F xs m d v) := by
  rw [← suffix_length d (n+1)]
  refine runs_of_block (suffix_deterministic d (n+1)) ?_ ?_
  · rw [suffix_length]
    exact suffix_prefix high regs value d n
  · intro H s hm live pl
    rw [suffix_length]
    change At H s.pc (fragment ctl (lowered (suffixText d (n+1))) s.pc) at pl
    rw [suffix_fragment] at pl
    subst m
    obtain ⟨t, result⟩ := suffix_exec pl live high regs value
    exact ⟨t, result.run_eq, result.mem⟩

/-- The library frame applies to the full state returned by the raw run. -/
theorem SuffixRun.outside {H : Program} {s t : State} {n : ℕ}
    (path : SuffixRun H s F xs d v (n+1) t) (high : 257 ≤ F)
    (regs : Regs F xs.length s.mem) (value : s.mem 224 = v) :
    SameOutside (suffixWrites F xs.length d) s.mem t.mem := by
  obtain ⟨_, u, _, _, _, hu, same, _⟩ := suffix_runs high regs value d n
  rw [path.mem, ← hu]
  exact same

end CVPRelease.Fresh
