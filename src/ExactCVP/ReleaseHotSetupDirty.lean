import ExactCVP.ReleaseHotSetupRead

/-!
# Dirty allocation and the literal library breakpoints

The fixed image assigns every pointer before first use. Its run requires
no initial zeroes at or above F. Cleanliness of the suffix above the new
cursor is inherited precisely when the caller already had that suffix.
-/
namespace CVPRelease.HotSetup

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open ActualTags (queries bitLift)
open TapeRAM (Tape image)
open Edge (ExactRun)

open FlagImage (Stage)

variable {P : Program} {x : State} {p F m n b : ℕ} {B : Basis m n} {t : Fin m → ℚ}
    {c : Bool} {s : Memory}

structure Written (c : Bool) (x : State) (p F b : ℕ) (B : Basis m n) (t : Fin m → ℚ)
    (w : Tape n) (z : State) : Prop where
  live : z.halted = false
  pc : z.pc = x.pc + length c
  result : Output c p F b B t w z.mem
  frame : SameOutside (writes c F m n) x.mem z.mem
  old : ∀ i, 257 ≤ i → i < F → z.mem i = x.mem i
  trial : ∀ i, 44 ≤ i → i < 200 → z.mem i = x.mem i
  above : ∀ i, cursor c F m n ≤ i → z.mem i = x.mem i
  clean : Guest.Clean (cursor c F m n) z.mem ↔ Guest.Clean (cursor c F m n) x.mem
  space : TapeRAM.baseline z ≤ TapeRAM.baseline x + 2 * price c F m n b x.pc

theorem dirty_stage (e : Source p F B t x.mem) (rank : c = true → LinearIndependent ℚ B.col)
    (live : x.halted = false) (here : Guest.Placed P x.pc (image (programText c) x.pc)) :
    let b := (cvpBits B t).length
    ∃ μ, Stage P x (price c F m n b x.pc) (Draw.fairBits n) (Written c x p F b B t) μ ∧
      μ.map (fun v => inspect v.state.mem m n) = (Draw.fairBits n).map (expected B t) := by
  intro b
  obtain ⟨a, y, j, h⟩ := trace e (WarmTargets.field_widths B t) rank live (P := P) here
  refine ⟨exits c m y j, ⟨h.segment.weaken (ticks_le ..), ?_, ?_⟩, ?_⟩
  · rw [exits, PMF.map_comp]; exact PMF.map_id _
  · intro v hv
    obtain ⟨w, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
    have low := e.low
    have top := (cursor_bounds c F m n).1
    rw [stop_eq] at top
    have keep (i : ℕ) (hi : 257 ≤ i ∧ i < F ∨ 44 ≤ i ∧ i < 200 ∨ cursor c F m n ≤ i) :
        (y w).mem i = x.mem i := h.frame w i (by rw [mem_writes, mem_scratch, shift]; omega)
    have above (i : ℕ) (hi : cursor c F m n ≤ i) := keep i (.inr (.inr hi))
    have clean : Guest.Clean (cursor c F m n) (y w).mem ↔ Guest.Clean (cursor c F m n) x.mem :=
      ⟨fun h i hi => (above i hi).symm.trans (h i hi), fun h i hi => (above i hi).trans (h i hi)⟩
    have mem : y w ∈ (run P (duration c m n (j w)) x).support :=
      h.segment.physical _ (exit_mem c m y j w)
    have growth := TapeRAM.run_growth mem
    have cost := h.clock low w
    have cap : TapeRAM.baseline (y w) ≤ TapeRAM.baseline x + 2*price c F m n b x.pc := by
      unfold b; omega
    exact ⟨⟨(h.endAt w).live, h.pc w, (h.endAt w).result, h.frame w,
      fun i l r => keep i (.inl ⟨l,r⟩), fun i l r => keep i (.inr (.inl ⟨l,r⟩)), above,
      clean, cap⟩, cost⟩
  · rw [exits, PMF.map_comp]
    apply congrArg (PMF.map · (Draw.fairBits n))
    funext w
    exact (h.endAt w).result.inspect_eq

structure Arguments (p F : ℕ) (B : Basis m n) (t : Fin m → ℚ) (s : Memory) : Prop where
  ptr : Pointers p F m n s
  regs : WarmTargets.Regs s (bases p F m n) n m
  mat : WarmTargets.MatrixAt s (bases p F m n).matrix B
  tgt : WarmTargets.ArrayAt s (bases p F m n).target t
  free : s 213 = (shift F m n : ℤ)

theorem prelude_exact (e : Source p F B t s) (b : ℕ) :
    ∃ u, ExactRun (window F m n b) prelude s u 31 (allocRegs ∪ descRegs) ∧
      Arguments p F B t u := by
  have room := e.room_in b
  obtain ⟨a, path, ready, rect⟩ := allocate_exact room e.toPorts
  obtain ⟨v, desc, ptr, regs, free⟩ := describe_exact room ready rect
  have pre := (path.enlarge Finset.subset_union_left).seq (desc.enlarge Finset.subset_union_right)
  have raw : WordsAt v p (CVPRelease.Input.fields B t) := by
    intro i
    have := e.high
    apply Eq.trans _ (e.wire i)
    apply pre.frame
    simp only [allocRegs, descRegs, Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton]
    omega
  obtain ⟨mat, tgt⟩ := split raw
  exact ⟨v, pre, ptr, regs, mat, tgt, free⟩

theorem prelude_runs (e : Source p F B t s) (b : ℕ) :
    Runs (window F m n b) prelude s 31 (allocRegs ∪ descRegs) (Arguments p F B t) ∧
    PrefixIn prelude s 31 (allocRegs ∪ descRegs) := by
  obtain ⟨_, path, args⟩ := prelude_exact e b
  exact ⟨path.runs args, path.writes⟩

/-- The literal 421-instruction and 776-instruction subprograms are at the
same physical PC after the 31 paid allocator instructions. -/
theorem breakpoints (e : Source p F B t x.mem) (live : x.halted = false)
    (here : Guest.Placed P x.pc (code x.pc)) :
    let b := (cvpBits B t).length
    let f := shift F m n
    let d := bases p F m n
    ∃ a, CacheRAM.Charged (window F m n b) P x a prelude 31 31
        (allocRegs ∪ descRegs) (Arguments p F B t) ∧
      At P a.pc (image WarmClear.Caches.trialText a.pc) ∧
      (∃ μ, WarmClear.Sampled P a f f b d B t μ) ∧
      (LinearIndependent ℚ B.col → ∃ ν, WarmClear.Caches.Trial P a f f b d B t ν) := by
  intro b f d
  have installed : At P x.pc (image (.seq prelude (.seq WarmClear.Caches.trialText restore)) x.pc) :=
    here
  obtain ⟨_, path, args⟩ := prelude_exact e b
  obtain ⟨a, paid⟩ := CacheRAM.charge path args (show (lowered prelude).size = 31 from rfl)
    live (P := P) installed.first
  have site : At P a.pc (image WarmClear.Caches.trialText a.pc) := by
    rw [paid.next]
    exact installed.second.first
  have fields := WarmTargets.field_widths B t
  have mat := (WarmTargets.qm_iff ..).mpr paid.result.mat
  have tgt := (WarmTargets.array_words ..).mp paid.result.tgt
  exact ⟨a, paid, site, WarmClear.sampled_law (e.layout b) le_rfl e.apart fields
    paid.result.regs mat tgt paid.result.free paid.live (P := P) site.first,
    fun rank => WarmClear.Caches.trial_law (e.layout b) le_rfl e.apart fields
      paid.result.regs paid.result.mat paid.result.tgt paid.result.free rank paid.live site⟩

#print axioms dirty_stage
#print axioms prelude_runs
#print axioms breakpoints
end CVPRelease.HotSetup
