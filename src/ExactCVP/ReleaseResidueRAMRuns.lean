import ExactCVP.ReleaseResidueRAMEmit

/-! End-to-end execution in the library's returning-fragment interface. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.ResidueRAM

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {n p H src dst i j : ℕ} {w : Window} {m u : LinftySVP.Algorithm.Memory}
    {x : Tape n H}

/-- Caller-visible contents, including the original full tape and descriptors. -/
structure Result (p src dst : ℕ) (x : Tape n H) (u : LinftySVP.Algorithm.Memory) : Prop
    extends Entry u p src dst x, Output u p src dst x

theorem Result.rejected (r : Result p src dst x u) (bad : p^n ≤ raw p x) :
    u 203 = 0 ∧ ∀ i : Fin n, u (dst+i.val) = 0 := by
  have h : accepted p x = 0 := ite_eq_right (Nat.not_lt.mpr bad)
  refine ⟨by rw [r.chosen, h]; rfl, fun i => ?_⟩
  rw [r.cells i, padded_val, h, Nat.zero_div, Nat.zero_mod, Nat.cast_zero]

theorem Result.success (r : Result p src dst x u) (ok : raw p x < p^n) :
    u 203 = (raw p x : ℤ) ∧
    ∀ i : Fin n, u (dst+i.val) = ((raw p x / p^i.val % p : ℕ) : ℤ) := by
  have h : accepted p x = raw p x := ite_eq_left ok
  refine ⟨by rw [r.chosen, h], fun i => ?_⟩
  rw [r.cells i, padded_val, h]

theorem Result.range (r : Result p src dst x u) (hp : 0 < p) (i : Fin n) :
    0 ≤ u (dst+i.val) ∧ u (dst+i.val) < (p : ℤ) := by
  rw [r.cells i, padded_val]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (Nat.mod_lt _ hp)⟩

theorem Entry.scratch (e : Entry m p src dst x) (l : Layout n H src dst)
    (fr : SameOutside ResidueRAM.scratch m u) : Entry u p src dst x :=
  e.frame l (fr.mono Finset.subset_union_left)

/-- The exact clock counts the control transfers as well as the arithmetic and I/O. -/
theorem residue_path (hp : 0 < p) (small : p < 2 ^ (H+17))
    (b : Bounds w n H src dst) (e : Entry m p src dst x) :
    ∃ u, Ticket.Path w (writes dst n) residueText m u (ticks p x) (reads src p x) ∧
      Result p src dst x u := by
  obtain ⟨y, f, d⟩ := prepare_path hp small b e
  have ey := e.scratch b.toLayout f.frame
  obtain ⟨v, g, sel⟩ := attempt_path hp small b ey d
  have ev := ey.scratch b.toLayout g.frame
  obtain ⟨u, k, out⟩ := emit_path hp small b ev sel
  have sub : scratch ⊆ writes dst n := Finset.subset_union_left
  have path := (Lookup.widenPath f sub).seq
    ((Lookup.widenPath g sub).seq (Lookup.widenPath k digit_sub))
  rw [List.append_nil, List.nil_append] at path
  have eq : ticks p x = 15+5*n+7*width n p +
      (9*width n p+8+branchTicks (p^n) (raw p x)+(8*n+6)) := by
    change 29+13*n+16*width n p+branchTicks (p^n) (raw p x) = _
    omega
  rw [eq]
  exact ⟨u, path, e.frame b.toLayout path.frame, out⟩

theorem residue_runs (hp : 0 < p) (small : p < 2 ^ (H+17))
    (b : Bounds w n H src dst) (e : Entry m p src dst x) :
    Runs w residueText m (budget n H) (writes dst n) (Result p src dst x) := by
  obtain ⟨_, f, out⟩ := residue_path hp small b e
  exact f.runs (ticks_le small x) out

theorem residue_prefix (hp : 0 < p) (small : p < 2 ^ (H+17))
    (b : Bounds w n H src dst) (e : Entry m p src dst x) :
    PrefixIn residueText m (ticks p x) (writes dst n) := by
  obtain ⟨_, f, _⟩ := residue_path hp small b e
  exact f.prefixIn

/-- Standalone price window computed from the public sizes and addresses. -/
theorem runs (hp : 0 < p) (small : p < 2 ^ (H+17))
    (l : Layout n H src dst) (e : Entry m p src dst x) :
    Runs (window n H src dst) residueText m (budget n H) (writes dst n) (Result p src dst x) :=
  residue_runs hp small l.bounds e

variable {P : LinftySVP.Algorithm.Program} {s z v : LinftySVP.Algorithm.State}

/-- All fields refer to one physical execution starting at the caller's PC. -/
structure Execution (w : Window) (P : LinftySVP.Algorithm.Program)
    (s z : LinftySVP.Algorithm.State) (p src dst : ℕ) (x : Tape n H) : Prop
    extends Lookup.Placed w P s z residueText (ticks p x) (budget n H) (writes dst n)
      (Result p src dst x) (reads src p x) where
  pos : 0 < p
  small : p < 2 ^ (H+17)
  bounds : Bounds w n H src dst
  entry : Entry s.mem p src dst x

theorem residue_placed (hp : 0 < p) (small : p < 2 ^ (H+17))
    (b : Bounds w n H src dst) (e : Entry s.mem p src dst x) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered residueText) s.pc)) :
    ∃ z, Execution w P s z p src dst x := by
  obtain ⟨_, f, out⟩ := residue_path hp small b e
  obtain ⟨z, placed⟩ := Lookup.Placed.of_path (post := Result p src dst x)
    f (ticks_le small x) out live code
  exact ⟨z, placed, hp, small, b, e⟩

theorem Execution.resident (f : Execution w P s z p src dst x)
    (hj : j ≤ ticks p x) (hv : v ∈ (LinftySVP.Algorithm.run P j s).support) :
    Entry v.mem p src dst x ∧ ∀ a, 210 ≤ a → a ≤ 225 → v.mem a = s.mem a := by
  have fr := f.toPlaced.during hj hv
  exact ⟨f.entry.frame f.bounds.toLayout fr, fun a lo hi => fr a (f.bounds.abi lo hi)⟩

theorem Execution.resume (f : Execution w P s z p src dst x) (extra : ℕ) :
    LinftySVP.Algorithm.run P (ticks p x + extra) s = LinftySVP.Algorithm.run P extra z := by
  rw [LinftySVP.Algorithm.run_add, f.toPlaced.returned, PMF.pure_bind]

#print axioms residue_path
#print axioms residue_runs
#print axioms residue_placed
#print axioms Execution.resident

end CVPRelease.ResidueRAM
