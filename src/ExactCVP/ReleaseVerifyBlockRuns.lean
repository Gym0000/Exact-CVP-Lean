import ExactCVP.ReleaseVerifyBlockBranch

/-! # Returning execution at the caller's actual program counter -/
namespace CVPRelease.VerifyBlock

open CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {N base L : ℕ} {W : Window} {hN : 0 < N} {x : Block N}
  {r : Option ℕ} {m u : Memory} {H : Program} {s t : State}

/-- Memory inputs for the standard resident layout. The scratch contents,
output, compiler control cell and all other memory are arbitrary. -/
structure Input (m : Memory) (base : ℕ) (x : Block N) (r : Option ℕ) : Prop where
  dim : m 210 = (N : ℤ)
  ptr : m 212 = (base : ℤ)
  encoded : BlockABI.Encoded m base x
  supply : Supply m r

theorem Input.keep (h : Input m base x r) (high : 256 < base) (fr : SameOutside writes m u) :
    Input u base x r := by
  obtain ⟨low, _, _, upper⟩ := preserved fr
  refine ⟨(low 210 (by decide) (by decide)).trans h.dim,
    (low 212 (by decide) (by decide)).trans h.ptr, ?_, ?_⟩
  · obtain ⟨a,b,c⟩ := h.encoded
    exact ⟨fun i j => (upper _ (by omega)).trans (a i j),
      fun i j => (upper _ (by omega)).trans (b i j),
      fun i j => (upper _ (by omega)).trans (c i j)⟩
  · have entry := h.supply
    cases r <;> simp only [Supply, low 246 (by decide) (by decide),
      low 245 (by decide) (by decide)] at entry ⊢ <;> exact entry

/-- Executable bit count, including an empty magnitude for zero. -/
def bitCount (a : ℕ) : ℕ := if a = 0 then 0 else a.log2 + 1

theorem bitCount_eq (a : ℕ) : bitCount a = addressBits a := by
  unfold bitCount
  split
  · subst a
    rfl
  · rename_i h
    exact Nat.le_antisymm (Nat.lt_size.mpr (Nat.log2_self_le h))
      (Nat.size_le.mpr Nat.lt_log2_self)

/-- Account for arbitrary candidates, including values with more bits
than the largest edge. No width assumption on the rest of memory is used. -/
def width (x : Block N) (r : Option ℕ) : ℕ := max (height x) (bitCount (r.getD 0))

def window (base N w : ℕ) : Window :=
  ⟨258, max 257 (base + N*N + N*N + N*N), w, by decide⟩

theorem room_window (base N w : ℕ) : Room (window base N w) base N :=
  ⟨lt_of_lt_of_le (by decide : 256 < 257) (le_max_left ..), le_max_right ..⟩

theorem Input.ready (h : Input m base x r) (hN : 0 < N) (high : 256 < base)
    (room : Room W base N) (hx : Fits x W.width)
    (hv : ∀ a, r = some a → a.size ≤ W.width) : Ready W hN base x r m :=
  ⟨room.ctrl, h.supply, fun a eq => ⟨room, separate_high high _,
    Widths.of_fits _ (hv a eq) hx, h.dim, h.ptr, h.encoded⟩⟩

theorem fits_of_height (x : Block N) {w : ℕ} (le : height x ≤ w) : Fits x w := by
  intro i j
  obtain ⟨a,b,c⟩ := height_spec x i j
  have scale := Nat.pow_le_pow_right (by decide : 0 < 2) le
  exact ⟨a.trans_le scale, b.trans_le scale, c.trans_le scale⟩

theorem Input.standard (h : Input m base x r) (hN : 0 < N) (high : 256 < base) :
    Ready (window base N (width x r)) hN base x r m :=
  h.ready hN high (room_window ..) (fits_of_height x (le_max_left ..))
    (by
      rintro a rfl
      change a.size ≤ max (height x) (bitCount a)
      rw [bitCount_eq]
      exact le_max_right ..)

/-- Exact steps, final frame and prefix in one reusable certificate. -/
theorem exact_run (start : Ready W hN base x r m) :
    ∃ u, Edge.ExactRun W text m u (ticks r) writes ∧ BlockABI.Result u (verify hN x r) := by
  obtain ⟨z, exec, out⟩ := checked start
  exact ⟨z, schedule_length hN base x r ▸ exec.path, out⟩

theorem runs (start : Ready W hN base x r m) :
    Runs W text m (ticks r) writes (fun z => BlockABI.Result z (verify hN x r) ∧
      BlockABI.observe N z = verify hN x r) := by
  obtain ⟨z, path, out⟩ := exact_run start
  exact path.runs ⟨out, BlockABI.observe_result z out⟩

/-- The resident ABI alone supplies the data bounds for this window. -/
theorem verify_runs (hN : 0 < N) (high : 256 < base) (input : Input m base x r) :
    Runs (window base N (width x r)) text m (ticks r) writes
      (fun z => BlockABI.Result z (verify hN x r) ∧ BlockABI.observe N z = verify hN x r ∧
        Input z base x r) :=
  (runs (input.standard hN high)).result fun _ frame out => ⟨out.1, out.2, input.keep high frame⟩

/-- Even the final memory on the short path is completely determined. -/
theorem abort_runs (top : 256 < W.hi) (flag : m 246 = 0) (N : ℕ) :
    Runs W text m 4 {250,256} (fun z => z = (m.update 250 0).update 256 1 ∧
      BlockABI.Result (N := N) z none ∧ BlockABI.observe N z = none) := by
  have out : BlockABI.Result (N := N) ((m.update 250 0).update 256 1) none := by
    change ((m.update 250 0).update 256 1) 250 = 0
    simp
  exact (abort_checked top flag).path.runs ⟨rfl, out, BlockABI.observe_result _ out⟩

/-- The price of 29 ticks in the RAM envelope, including absolute jump targets. -/
def time (W : Window) (L : ℕ) :=
  let a := bitCount (max W.hi L)
  (1 + 3*a + Nat.pow (W.width + a + 3) 2) * 29

theorem time_eq (W : Window) (L : ℕ) :
    time W L = (1 + 3 * addressBits (max W.hi L) +
      (W.width + addressBits (max W.hi L) + 3)^2) * 29 := by
  unfold time
  rw [bitCount_eq]
  rfl

theorem time_unit (W : Window) (L : ℕ) : time W L = W.unit L * 29 := time_eq W L

/-- A deterministic, live breakpoint in the surrounding program. The same
endpoint serves all price limits covering the continuation PC. -/
structure Return (W : Window) (hN : 0 < N) (base : ℕ) (x : Block N) (r : Option ℕ)
    (H : Program) (s t : State) : Prop where
  pc : t.pc = s.pc + 32
  live : t.halted = false
  result : BlockABI.Result t.mem (verify hN x r)
  frame : SameOutside writes s.mem t.mem
  footprint : PrefixIn text s.mem (ticks r) writes
  targets : WritePrefix H s (ticks r) writes
  access : Chunks.Follows H s (schedule hN base x r)
  span : ∀ L, s.pc + 32 ≤ L → Span W L H s t (ticks r)

theorem placed (start : Ready W hN base x r s.mem) (live : s.halted = false)
    (here : At H s.pc (code s.pc)) : ∃ t, Return W hN base x r H s t := by
  obtain ⟨z, exec, out⟩ := checked start
  have path : Edge.ExactRun W text s.mem z (ticks r) writes :=
    schedule_length hN base x r ▸ exec.path
  obtain ⟨v, mem, pc, running, spans⟩ := path.steps s rfl
  subst z
  exact ⟨v, pc, running live, out, path.frame, path.writes, path.writes H s rfl live here,
    exec.access H s rfl live here, spans H live here⟩

namespace Return
variable (ret : Return W hN base x r H s t)
include ret

theorem read : BlockABI.observe N t.mem = verify hN x r :=
  BlockABI.observe_result _ ret.result

theorem ordinary : observe N t.mem = verify hN x r := observe_result ret.result

theorem run_eq : run H (ticks r) s = PMF.pure t := (ret.span _ le_rfl).run

theorem member : t ∈ (run H (ticks r) s).support := by rw [ret.run_eq, PMF.mem_support_pure_iff]

theorem resume (fuel : ℕ) (enough : ticks r ≤ fuel) :
    run H fuel s = run H (fuel - ticks r) t := by
  conv_lhs => rw [← Nat.add_sub_of_le enough, run_add, ret.run_eq, PMF.pure_bind]

theorem frame_at {j : ℕ} (hj : j ≤ ticks r) {z : State} (hz : z ∈ (run H j s).support) :
    SameOutside writes s.mem z.mem :=
  ret.targets.frame j hj z hz

theorem time_bound (limit : s.pc + 32 ≤ L) : t.time ≤ s.time + time W L := by
  rw [time_unit]
  exact (ret.span L limit).time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (ticks_le r)) _)

theorem well (wf : WellFormed s) : WellFormed t :=
  Verdict.run_wellFormed H (ticks r) wf ret.member

theorem peak_bound (limit : s.pc + 32 ≤ L) (wf : WellFormed s) :
    t.peak ≤ s.peak + 2 * time W L := by
  have := ret.time_bound limit
  have := peak_le_initial_plus_twice_elapsed H (ticks r) s t wf ret.member
  omega

theorem sound {p : Coord N} (found : observe N t.mem = some p) :
    r = some (value x 0 p) ∧ decode hN (value x 0 p) = p :=
  verify_sound hN x (ret.ordinary.symm.trans found)

end Return

theorem placed_code (before after : Program) :
    At (before ++ code before.length ++ after) before.length (code before.length) := by
  intro i hi
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- No input-dependent placement or continuation assumption is needed. -/
theorem verify_placed (hN : 0 < N) (high : 256 < base) (input : Input s.mem base x r)
    (live : s.halted = false) (here : At H s.pc (code s.pc)) :
    let w := window base N (width x r)
    ∃ t, Return w hN base x r H s t ∧ run H (ticks r) s = PMF.pure t ∧
      BlockABI.observe N t.mem = verify hN x r ∧ t.time ≤ s.time + time w (s.pc+32) ∧
      ∀ j ≤ ticks r, ∀ z ∈ (run H j s).support, Input z.mem base x r := by
  obtain ⟨z, ret⟩ := placed (input.standard hN high) live here
  exact ⟨z, ret, ret.run_eq, ret.read, ret.time_bound le_rfl,
    fun _ hj _ hz => input.keep high (ret.frame_at hj hz)⟩

#print axioms width
#print axioms window
#print axioms time
#print axioms runs
#print axioms verify_runs
#print axioms abort_runs
#print axioms placed
#print axioms Return.resume
#print axioms Return.time_bound
#print axioms Return.peak_bound
#print axioms verify_placed

end CVPRelease.VerifyBlock
