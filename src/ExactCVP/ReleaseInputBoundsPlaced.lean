import ExactCVP.ReleaseInputBoundsService

/-!
# Physical use of the preprocessing bounds

The two fragments are the supplied warm target loop and the returning
decoder. We charge the actual placed executions. No initial values are
required of destination cells or of the parser's temporary words.
-/

namespace CVPRelease.InputBounds

open Spec (Basis svpBits fractions)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm (Memory State Program run addressBits EveryExecution)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib (PrefixIn WordsAt qm)
open RSA.RAM.Lib.Compose (Runs)
open CVP.Parameters (Cost)
open ActualTags (queries)
open WarmTargets (ticks width halfBits)
open CVPRelease.Flow (Exit Segment)

variable {m n k L : ℕ} {B : Basis m n} {t : Fin m → ℚ} {s : CVPBase.LLLState m n}

theorem warm_ticks (hm : m ≤ L) (hn : n ≤ L) :
    ticks m n (base L ^ 3) ≤ 193 * base L ^ 5 := by
  have h1 := one_le_power L 4
  have h2 := one_le_power L 5
  have h3 := (to_base hn).trans (le_power L (d := 4) (by decide))
  have hw := warm_width hn
  have hh : halfBits n (base L ^ 3) ≤ 4 * base L ^ 4 :=
    le_trans (by unfold width; omega) hw
  rw [WarmTargets.ticks_eq]
  calc
    _ ≤ base L * (190 * base L ^ 4) + 3 :=
      Nat.add_le_add_right (Nat.mul_le_mul (to_base hm) (by omega)) _
    _ = 190 * base L ^ 5 + 3 := by ring
    _ ≤ _ := by omega

/-- The cost of address relocation is kept separate from the public
size. The estimate is valid for an arbitrary enclosing host length. -/
theorem warm_time (hm : m ≤ L) (hn : n ≤ L) (a : ℕ) :
    WarmTargets.time m n (base L ^ 3) a ≤ W L * (a+1)^2 := by
  let z := base L ^ 4 * (a+1)
  have ha : a+1 ≤ z := Nat.le_mul_of_pos_left _ (one_le_power ..)
  have hb : base L ^ 4 ≤ z := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hz : z ≤ z^2 := Nat.le_self_pow (by decide) _
  have hw := warm_width hn
  have sq : (width n (base L ^ 3) + a + 3)^2 ≤ 64 * z^2 := by
    calc
      _ ≤ (8*z)^2 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by ring
  rw [WarmTargets.time]
  calc
    _ ≤ 68 * z^2 * (193 * base L ^ 5) := Nat.mul_le_mul (by omega) (warm_ticks hm hn)
    _ = (13124 * base L ^ 13) * (a+1)^2 := by unfold z; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (power_le_W L (by decide) (by decide))

/-- Arbitrary placement of the fixed 111-instruction loop. The two
stored rational arrays correspond to the very same tag and reached basis. -/
theorem BeforeTables.placed_targets (h : BeforeTables B t s L k)
    {V : Window} {d : WarmTargets.Bases} {mem : Memory} {w : Fin n → Bool}
    (layout : WarmTargets.Layout V d m n) (regs : WarmTargets.Regs mem d n m)
    (mat : WordsAt mem d.matrix (qm s.basis))
    (target : WordsAt mem d.target (fractions (List.ofFn t)))
    (tape : TapeRAM.Resident mem d.tape w) :
    let b := base L ^ 3
    let E := WarmTargets.writes d.left d.right m
    Runs (WarmTargets.window V.hi n b) WarmTargets.targets mem (W L) E (fun u =>
      WarmTargets.Result d b s.basis t w u ∧
      WordsAt u d.left (fractions (List.ofFn (queries s.basis t w).1)) ∧
      WordsAt u d.right (fractions (List.ofFn (queries s.basis t w).2)) ∧
      SameOutside E mem u ∧
      ∃ j ≤ W L, PrefixIn WarmTargets.targets mem j E ∧
        ∀ (H : Program) (a : State), a.mem = mem → a.halted = false →
          At H a.pc (WarmTargets.code a.pc) →
          let D := W L * (addressBits (max V.hi H.length) + 1)^2
          ∃ z, z.mem = u ∧ run H j a = PMF.pure z ∧
            WarmTargets.Placed V.hi b d s.basis t w H a z j ∧
            z.time ≤ a.time + D ∧ TapeRAM.PrefixSafe H a j D E) := by
  intro b E
  have upper := (warm_ticks h.original.rows h.original.cols).trans
    (power_le_W L (by decide) (by decide))
  obtain ⟨u, j, steps, hj, ⟨result, left, right, i, hi, pre, placed⟩, frame, write⟩ :=
    WarmTargets.warm_targets layout h.targets.sources regs mat target tape
  refine ⟨u, j, steps, hj.trans upper, ⟨result, left, right, frame, i, hi.trans upper,
    pre, ?_⟩, frame, write⟩
  intro H a memEq live atPC D
  obtain ⟨z, hz, actual, _, safe⟩ := placed H a memEq live atPC
  have cost := warm_time h.original.rows h.original.cols (addressBits (max V.hi H.length))
  refine ⟨z, hz, actual.run_eq, actual, actual.time_bound.trans (Nat.add_le_add_left cost _), ?_⟩
  intro l hl v hv
  obtain ⟨runLive, same, elapsed, peak, space⟩ := safe l hl v hv
  have twice := Nat.mul_le_mul_left 2 cost
  exact ⟨runLive, same, elapsed.trans (Nat.add_le_add_left cost _),
    peak.trans (Nat.add_le_add_left twice _), space.trans (Nat.add_le_add_left twice _)⟩

variable {r f p out d : ℕ} {S H : Program} {a : State} {F P I U : Cost}
  {Q : Basis m r} {x : Greedy.Tapes n} {ρ : ℝ}

/-- Per-exit evidence includes every committed word, even if the rank
gate ultimately rejects this observation. The write frame uses the number
of completed fields, not the capacity of the entire destination. -/
structure DecoderExit (H : Program) (a : State) (f out d : ℕ) (Q : Basis m r)
    (L charge : ℕ) (y : Exit Simulation.Mark) : Prop where
  reached : y.state ∈ (run H y.ticks a).support
  live : y.state.halted = false
  elapsed : y.state.time ≤ a.time + charge
  peak : y.state.peak ≤ a.peak + 2 * charge
  committed : (y.state.mem 11).toNat < W L
  cells : ∀ j < (y.state.mem 11).toNat, (y.state.mem (d+j)).natAbs.size ≤ W L ∧
    Decode.Stored H a y.ticks (d+j) (y.state.mem (d+j))
  suffix : let c := ShortBits.cap (svpBits Q).length
           ∃ z : Exit Simulation.Mark, ∃ fs tail j, y.value = z.value ∧ y.ticks = z.ticks + j ∧
             Decode.Returned H f out d r c y.value.guest.mem z.state y.state fs tail j ∧
             PrefixIn Decode.text z.state.mem j (Parse.Dynamic.domain d fs.length) ∧
             SameOutside (Parse.Dynamic.domain d fs.length) z.state.mem y.state.mem ∧
             Runs (Decode.window f c) Decode.text z.state.mem (Decode.fuel c)
               (Parse.Dynamic.domain d fs.length) (Decode.Result r c out d y.value.guest.mem fs tail)

theorem Request.exit (h : Request Q L) {μ : PMF (Exit Simulation.Mark)}
    {y : Exit Simulation.Mark} {time charge : ℕ}
    (exec : Decode.Run H S f p out d r a (svpBits Q) time μ)
    (cost : Decode.price f p a.pc S.length (svpBits Q).length time ≤ charge)
    (hy : y ∈ μ.support) : DecoderExit H a f out d Q L charge y := by
  have ok := exec.valid y hy
  obtain ⟨_, _, link⟩ := exec.linked
  obtain ⟨z, _, same, fs, tail, j, ret, ticks⟩ := link y hy
  have count : (y.state.mem 11).toNat = fs.length := by
    rw [ret.result.parsed.count, Int.toNat_natCast]
  refine ⟨ok.reachable, ok.live, ok.elapsed.trans (Nat.add_le_add_left cost _),
    ok.peak.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ cost) _),
    count.trans_lt (ret.count_lt.trans_le h.quota), ?_,
    z, fs, tail, j, same, ticks, ret, ret.pre, ret.frame, ret.runs⟩
  intro i hi
  obtain ⟨_, width, le⟩ := ret.result.parsed.field i (hi.trans_eq count)
  obtain ⟨l, hl, u, hu, live, hit, addr, val, _⟩ := exec.store_on_path hy i hi
  exact ⟨(width.trans le).trans (ret.source.short.le.trans h.quota),
    l, hl, u, hu, live, hit, addr, val⟩

/-- Every recorded proposal can be observed on a return of this placed
call. Given the decoder's placement and entry contract, only a bound on
the actual guest execution is needed. No success probability is used. -/
theorem History.placed (h : History B S U x L) (i : Fin n)
    (pl : Guest.Placed H a.pc (Decode.code a.pc S))
    (st : Decode.Start f p out d (n-i.val) a (svpBits (Greedy.query B x i)))
    (hf : f ≤ F n L) (hp : p ≤ P n L) (hi : a.pc ≤ I n L)
    (bounded : let bs := svpBits (Greedy.query B x i)
               let b := U (n-i.val) bs.length
               EveryExecution S bs (b+1) b b (fun _ => True)) :
    let Q := Greedy.query B x i
    let b := U (n-i.val) (svpBits Q).length
    let charge := price S U F P I n L
    ∃ μ, Decode.Run H S f p out d (n-i.val) a (svpBits Q) b μ ∧
      Segment H a charge μ ∧
      μ.map (fun y => Decode.observe (n-i.val) d y.state.mem) =
        Greedy.decodedCall S U (n-i.val) Q ∧
      (∀ o ∈ x i, ∃ y ∈ μ.support, Decode.observe (n-i.val) d y.state.mem = o) ∧
      ∀ y ∈ μ.support, DecoderExit H a f out d Q L charge y := by
  intro Q b charge
  obtain ⟨μ, exec⟩ := Decode.total pl st bounded
  have cost := (h.call i).2 hf hp hi
  have law : μ.map (fun y => Decode.observe (n-i.val) d y.state.mem) =
      Greedy.decodedCall S U (n-i.val) Q := exec.replyLaw
  refine ⟨μ, exec, exec.physical.weaken ((SvcRate.ticks_le_price ..).trans cost), law, ?_,
    fun _ hy => (h.steps i).request.exit exec cost hy⟩
  intro o ho
  apply (PMF.mem_support_map_iff ..).mp
  rw [law]
  exact (h.realized i).2 o ho

/-- A fixed exact solver discharges the execution premise at every
projected rank, including on histories that have already missed. -/
theorem Request.bounded (h : Request Q L) (hs : Spec.ExactSVP S ρ) :
    let bs := svpBits Q
    let b := Rect.cost hs r bs.length
    EveryExecution S bs (b+1) b b (fun _ => True) :=
  (Rect.query_trial Q hs h.positive h.legal).1

#print axioms WarmTargets.targets
#print axioms WarmTargets.code
#print axioms Decode.text
#print axioms Decode.code
#print axioms warm_ticks
#print axioms warm_time
#print axioms BeforeTables.placed_targets
#print axioms Request.exit
#print axioms History.placed
#print axioms Request.bounded

end CVPRelease.InputBounds
