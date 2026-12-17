import ExactCVP.ReleaseMatrixDrawCost

open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm (Memory State Program run run_add bits addressBits)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber

namespace CVPRelease.MatrixDraw

open LinftySVP.Algorithm (Instr step run_one instructionCost coin)

/-- Weight just the fetched physical random-bit instruction. -/
def flipCost : Instr → ℕ
  | .randBit _ => 1
  | .const .. | .add .. | .sub .. | .mul .. | .emod .. | .ediv .. | .load ..
  | .store .. | .jmpPos .. | .halt => 0

/-- Successive physical states and their fetched opcodes. -/
structure Path (P : Program) (s : State) (k : ℕ) (q : ℕ → State) (op : ℕ → Instr) : Prop where
  start : q 0 = s
  live : ∀ i < k, (q i).halted = false
  fetch : ∀ i < k, P[(q i).pc]? = some (op i)
  follow : ∀ i < k, q (i+1) ∈ (step P (q i)).support

/-- Every path of the prescribed length uses exactly the specified number of coins. -/
def Uses (P : Program) (s : State) (k n : ℕ) : Prop :=
  ∀ q op, Path P s k q op → ∑ i ∈ Finset.range k, flipCost (op i) = n

variable {P : Program} {s z : State} {k j n m : ℕ} {q : ℕ → State} {op : ℕ → Instr}

theorem Path.support (p : Path P s k q op) (hj : j ≤ k) :
    q j ∈ (run P j s).support := by
  induction j with
  | zero => exact (PMF.mem_support_pure_iff ..).mpr p.start
  | succ i ih =>
    rw [run_add]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨q i,ih (by omega),by rw [run_one]; exact p.follow i hj⟩

theorem Path.take (p : Path P s k q op) (hj : j ≤ k) : Path P s j q op :=
  ⟨p.start,fun i hi => p.live i (hi.trans_le hj),fun i hi => p.fetch i (hi.trans_le hj),
   fun i hi => p.follow i (hi.trans_le hj)⟩

theorem Path.drop (p : Path P s (k+j) q op) :
    Path P (q k) j (fun i => q (k+i)) (fun i => op (k+i)) :=
  ⟨rfl,fun _ hi => p.live _ (Nat.add_lt_add_left hi k),
    fun _ hi => p.fetch _ (Nat.add_lt_add_left hi k),fun _ hi => p.follow _ (Nat.add_lt_add_left hi k)⟩

theorem path_of_charges {xs : List ℕ} (h : RouteKeysRAM.Charges P s z xs) :
    ∃ q op, Path P s xs.length q op ∧ q xs.length = z ∧
      ∑ i ∈ Finset.range xs.length, instructionCost (q i).mem (op i) = xs.sum := by
  induction h with
  | done s =>
    exact ⟨fun _ => s,fun _ => .halt,⟨rfl,by simp,by simp,by simp⟩,rfl,by simp⟩
  | @next s t z o xs live fetch stepOk _ ih =>
    obtain ⟨v,f,tr,endp,cost⟩ := ih
    refine ⟨fun i => Nat.casesOn i s v,fun i => Nat.casesOn i o f,
      ⟨rfl,?_,?_,?_⟩,endp,?_⟩
    · rintro (_|i) hi
      · exact live
      · exact tr.live i (Nat.lt_of_succ_lt_succ hi)
    · rintro (_|i) hi
      · exact fetch
      · exact tr.fetch i (Nat.lt_of_succ_lt_succ hi)
    · rintro (_|i) hi
      · change v 0 ∈ _
        rw [tr.start]
        exact stepOk
      · exact tr.follow i (Nat.lt_of_succ_lt_succ hi)
    · rw [List.length_cons,Finset.sum_range_succ',List.sum_cons,Nat.add_comm]
      exact congrArg (_ + ·) cost

namespace Uses

theorem seq (first : Uses P s k n) (rest : ∀ u ∈ (run P k s).support, Uses P u j m) :
    Uses P s (k+j) (n+m) := by
  intro q op tr
  rw [Finset.sum_range_add,first q op (tr.take (by omega))]
  exact congrArg (n + ·) (rest _ (tr.support (by omega)) _ _ tr.drop)

theorem append (first : Uses P s k n) (eq : run P k s = PMF.pure z)
    (last : Uses P z j m) : Uses P s (k+j) (n+m) := by
  apply first.seq
  rw [eq]
  intro u hu
  obtain rfl := (PMF.mem_support_pure_iff ..).mp hu
  exact last

theorem single {o : Instr} (fetch : P[s.pc]? = some o) : Uses P s 1 (flipCost o) := by
  intro q op tr
  have head := tr.fetch 0 (by decide)
  rw [tr.start,fetch] at head
  simp [Option.some.inj head]

/-- A coin has two distinct successors regardless of the old register value. -/
theorem nontrivial {r : ℕ} (live : s.halted = false) (fetch : P[s.pc]? = some (.randBit r)) :
    step P s ≠ PMF.pure z := by
  intro eq
  let f := fun b : Bool => s.advance (instructionCost s.mem (.randBit r)) (s.pc+1)
    (s.mem.update r (if b then 1 else 0)) false
  have fair : step P s = coin.map f := by
    simp [step,FasterSVP.RAM.step,live,fetch,f,coin,instructionCost]
  have both (b : Bool) : f b = z := by
    apply (PMF.mem_support_pure_iff ..).mp
    rw [← eq,fair]
    have hb : b ∈ coin.support := by
      rw [← Pilot.B.drawUniform_bool]
      exact Pilot.B.drawUniform_mem b
    exact (PMF.mem_support_map_iff ..).mpr ⟨b,hb,rfl⟩
  have bad := congrArg (fun u : State => u.mem r) ((both true).trans (both false).symm)
  simp [f,FasterSVP.RAM.State.advance] at bad

theorem pure_prefix (h : ∀ i ≤ k, ∃ u, run P i s = PMF.pure u) : Uses P s k 0 := by
  intro q op tr
  apply Finset.sum_eq_zero
  intro i hi
  have lt := Finset.mem_range.mp hi
  obtain ⟨u,hu⟩ := h i lt.le
  obtain ⟨v,hv⟩ := h (i+1) lt
  have eq : q i = u := by
    have := tr.support lt.le
    rwa [hu,PMF.mem_support_pure_iff] at this
  rw [run_add,hu,PMF.pure_bind,run_one,← eq] at hv
  have no : ∀ r, op i ≠ .randBit r := fun r e =>
    nontrivial (tr.live i lt) ((tr.fetch i lt).trans (congrArg some e)) hv
  cases o : op i <;> first | rfl | exact False.elim (no _ o)

theorem of_steps {W : Window} {t : Text} {v : Memory}
    (clean : coinFree (lowered t) = true) (path : Steps W t s.mem v k)
    (live : s.halted = false) (atCode : At P s.pc (TapeRAM.image t s.pc))
    (done : run P k s = PMF.pure z) : Uses P s k 0 := by
  obtain ⟨_,_,tr⟩ := WeighAll.trace_of_steps clean path live atCode done
  exact pure_prefix fun i hi => ⟨_,tr.path i hi⟩

end Uses

end CVPRelease.MatrixDraw
