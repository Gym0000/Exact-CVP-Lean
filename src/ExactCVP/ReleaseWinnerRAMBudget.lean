import ExactCVP.ReleaseWinnerRAMCode

namespace CVPRelease.WinnerRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open StableLast (Area)
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, bits → bitCount,
  addressBits → addrBits, run → execute
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → opWrite

/-! # Per-instruction operand and address bounds

Keep the actual operands of indirect loads and stores, jump guards and
constants in the certificate. The data width is independent of code placement.
-/

open LinftySVP.Algorithm renaming Instr → Ins, instructionCost → cost

def light : Ins → Bool
  | .const .. | .add .. | .sub .. | .load .. | .store .. | .jmpPos .. => true
  | _ => false

def simple (ops : Ops) : Bool := ops.all fun op => light (op.lower bank 0).instruction

def addressWidth (W : Window) (L : ℕ) := addrBits (max W.hi L)
def operandWidth (W : Window) := (W.env 0).width
def bitPrice (W : Window) (L : ℕ) := 1 + 3 * addressWidth W L + 2 * operandWidth W

def Priced (W : Window) (L : ℕ) (m : Mem) (op : Ins) : Prop :=
  light op = true ∧ FitsPrice (addressWidth W L) (operandWidth W) m op

def Metered (W : Window) (t : Text) (m : Mem) (k : ℕ) : Prop :=
  ∀ (P : Prog) (s : CPU), s.mem = m → s.halted = false →
    AtPC P s.pc (codeAt ctl (lowered t) s.pc) → ∀ L, s.pc+(lowered t).size ≤ L →
    AtSteps P k s (Priced W L)

variable {W : Window} {L k j : ℕ} {m v : Mem} {P : Prog} {s z : CPU} {a b : Text}

theorem Priced.cost_le {op : Ins} (h : Priced W L m op) :
    cost m op ≤ bitPrice W L := by
  obtain ⟨basic, addr, word⟩ := h
  have widths : ∀ x ∈ pricedAddresses m op, addrBits x ≤ addressWidth W L :=
    fun x hx => Nat.size_le.mpr (addr x hx)
  cases op <;> simp [light] at basic
  all_goals
    simp [pricedAddresses, memoryAddresses, operands, addrBits, bitCount] at widths word
    simp only [cost, FasterSVP.RAM.Instr.cost, bitPrice]
    omega

theorem join_meter (path : execute P k s = PMF.pure z)
    (first : AtSteps P k s (Priced W L)) (second : AtSteps P j z (Priced W L)) :
    AtSteps P (k+j) s (Priced W L) := by
  intro t ht u hu
  by_cases early : t < k
  · exact first t early u hu
  · rw [show t = k+(t-k) by omega, LinftySVP.Algorithm.run_add, path, PMF.pure_bind] at hu
    exact second (t-k) (by omega) u hu

theorem Metered.seq (path : Steps W a m v k) (first : Metered W a m k)
    (second : Metered W b v j) : Metered W (.seq a b) m (k+j) := by
  intro P s hm live code L limit
  change s.pc+((lowered a).size+(lowered b).size) ≤ L at limit
  obtain ⟨z, mem, pc, hz, span⟩ := path s hm
  exact join_meter (span P live code.first L (by omega)).run
    (first P s hm live code.first L (by omega))
    (second P z mem (hz live) (pc ▸ code.second) L (by omega))

theorem meter_one {op : Ins} (fetch : P[s.pc]? = some op) (h : Priced W L s.mem op) :
    AtSteps P 1 s (Priced W L) := by
  intro j hj u hu _ i hi
  obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
  obtain rfl : u = s := (PMF.mem_support_pure_iff _ _).mp hu
  exact (Option.some.inj (fetch.symm.trans hi)) ▸ h

theorem meter_atom (op : Named.Op (Fin 256)) (safe : safeOp W m (op.lower bank 0))
    (basic : light (op.lower bank 0).instruction = true) : Metered W (.atom op) m 1 := by
  intro P s hm _ code L _
  have fetch : P[s.pc]? = some (op.lower bank 0).instruction := by
    simpa [codeAt, LinftySVP.Algorithm.Structured.locations, LinftySVP.Algorithm.Structured.Event.instruction, Named.Stmt.lower] using
      code 0 (by simp [codeAt, LinftySVP.Algorithm.Structured.locations, Named.Stmt.lower])
  apply meter_one fetch
  rw [hm]
  exact ⟨basic, (op_bounds safe L).2.1, safe.2⟩

theorem meter_block (ops : Ops) (safe : safeBlock W ops m) (basic : simple ops = true) :
    Metered W (block ops) m ops.length := by
  induction ops generalizing m with
  | nil =>
    intro _ _ _ _ _ _ _ j hj
    exact (Nat.not_lt_zero _ hj).elim
  | cons op ops ih =>
    obtain ⟨head, tail⟩ : light (op.lower bank 0).instruction = true ∧ simple ops = true := by
      simpa [simple] using basic
    simpa only [block, List.length_cons, Nat.add_comm 1] using
      Metered.seq (Steps.atom op safe.1 safe.2.1) (meter_atom op safe.2.1 head) (ih safe.2.2 tail)

theorem fits_addr {x : ℕ} (h : x ≤ max W.hi L) : x < 2 ^ addressWidth W L :=
  h.trans_lt (Nat.size_le.mp (le_refl _))

theorem meter_jump {r target : ℕ} (fetch : P[s.pc]? = some (.jmpPos r target))
    (hr : r < W.hi) (ht : target ≤ L) (hw : bitCount (s.mem r) ≤ operandWidth W) :
    AtSteps P 1 s (Priced W L) := by
  apply meter_one fetch
  have a := fits_addr (W := W) (L := L) (hr.le.trans (le_max_left ..))
  have b := fits_addr (W := W) (L := L) (ht.trans (le_max_right ..))
  exact ⟨rfl, by simpa [FitsPrice, pricedAddresses, operands] using And.intro (And.intro a b) hw⟩

theorem meter_transfer {target : ℕ} (live : s.halted = false)
    (code : AtPC P s.pc [.const ctl 1, .jmpPos ctl target]) (room : ctl < W.hi)
    (limit : target ≤ L) : AtSteps P 2 s (Priced W L) := by
  have first : P[s.pc]? = some (.const ctl 1) := by simpa using code 0 (by simp)
  have second : P[s.pc+1]? = some (.jmpPos ctl target) := by simpa using code 1 (by simp)
  have addr := fits_addr (W := W) (L := L) (room.le.trans (le_max_left ..))
  have one : bitCount (1 : ℤ) ≤ operandWidth W := address_word (i := 1) (by
    change 256 < W.hi at room
    omega)
  have path : execute P 1 s = PMF.pure (constState s ctl 1) := by
    rw [LinftySVP.Algorithm.run_one, step_const P s ctl 1 live first]
  apply join_meter (j := 1) path
  · apply meter_one first
    exact ⟨rfl, by simpa [FitsPrice, pricedAddresses, memoryAddresses, operands] using And.intro addr one⟩
  · apply meter_jump second room limit
    simpa [LinftySVP.Algorithm.constState, FasterSVP.RAM.State.advance] using one

#print axioms bitPrice
#print axioms Priced.cost_le
#print axioms meter_block

end CVPRelease.WinnerRAM
