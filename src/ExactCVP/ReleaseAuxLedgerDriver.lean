import ExactCVP.ReleaseAuxLedgerWidths

/-!
# Paying for the list driver

The scan occurs also on the final frame. The two jumps that read a
frontier use a maximum with the loop unit. Bounding this maximum by a
sum keeps the dependence on that unit linear, even on the exit path.
-/
namespace CVPRelease.AuxLedger

open LinftySVP.Algorithm (State)
open ListSpine (Entry desc seed variance pick price firstFee exitFee ceiling)
open RootReturn (Data)
open WindowStep (inputBits)
open SmallDispatch (branchFee)
open SpineBudget (rowLimit)

variable {m n H g a b pc grow unit U : ℕ} {D : Data m n} {s : State}

/-- The original save, the setup block and the downward record builder. -/
def down (b : ℕ) := ReverseRAM.charge b b 46 +
  (LayerPrice.move 9 (4*b) + SpineRAM.polynomial b b b (9*b+32))

def scanWidth (b : ℕ) :=
  2*fields b + 2*b + 24*(b+2) + Nat.pow (b+2) 3 + levels b + 32

def scanTicks (b : ℕ) := 54 + 7*(b+2) + 6*levels b

/-- One descriptor scan and the test on the remaining count. -/
def scan (b : ℕ) :=
  ReverseRAM.charge (3*b+16) (scanWidth b) (scanTicks b) + (9+b+b)

/-- Fixed part of a jump that tests the frontier. -/
def jump (b : ℕ) := 9+b+(b+5)

def rise (b : ℕ) := LayerPrice.move 4 (b+5) + (b+1)*(scan b + jump b)

def exitWidth (b : ℕ) := 8*b + 6 + Nat.pow (b+2) 3

def leave (b : ℕ) := ReverseRAM.charge b (exitWidth b) 22

def overhead (b : ℕ) := down b + rise b + leave b

/-- The worker, one back edge per emission, and a final cursor jump. -/
def listScalar (b U : ℕ) := overhead b + (2*b+1)*scalar b U

def listFee (n d b U : ℕ) := (rowLimit n d + 1)*listScalar b U

theorem charge_mono {A B k A' B' k' : ℕ} (a : A ≤ A') (w : B ≤ B') (t : k ≤ k') :
    ReverseRAM.charge A B k ≤ ReverseRAM.charge A' B' k' := by
  simp only [ReverseRAM.charge,Nat.pow_eq]
  gcongr

theorem down_poly {f A : ℕ} (rank : n ≤ b) (data : f ≤ b) (pos : A ≤ 9*b+32) :
    SpineRAM.polynomial n n.size f A ≤ SpineRAM.polynomial b b b (9*b+32) := by
  have len := (Setup.size_self n).trans rank
  simp only [SpineRAM.polynomial,Nat.pow_eq]
  gcongr

theorem first_le (e : Entry D H g a s) (h : Sizes D H pc grow b) :
    firstFee D H a pc ≤ down b := by
  have base := (Nat.size_le_size ((Nat.le_add_right ..).trans
    (e.extent.trans (Nat.le_add_right H 14)))).trans h.heap
  have rank := (Setup.size_self n).trans h.rank
  have pos := h.address (off := 285) (by decide)
  have inp := h.data
  have high := h.heap
  rw [firstFee,DownStart.cost_eq,down]
  refine Nat.add_le_add (charge_mono high h.words le_rfl)
    (Nat.add_le_add ?_ (down_poly h.rank inp (by omega)))
  exact (ScheduleRAM.budget_mono (n := 9) (by omega :
    n.size + a.size + (H+14).size + inputBits (LevelReuse.prepare D.A D.t) (seed D) ≤ 4*b)).2

theorem scan_le (e : Entry D H g a s) (h : Sizes D H pc grow b) :
    RiseLoop.scanCost (desc D H g a) (pc+285) ≤ scan b := by
  let x := desc D H g a
  have len := rank_length h.rank
  have pow := depth_le h.rank
  have rank := h.rank
  have pair : x.fieldBits ≤ fields b := fieldBits_le e h
  have width : SpineRise.width n x.fieldBits ≤ scanWidth b := by
    simp only [SpineRise.width,scanWidth,Nat.pow_eq]
    gcongr
  have count : SpineRise.stepBound n ≤ scanTicks b := by
    unfold SpineRise.stepBound scanTicks
    omega
  have rn := (Setup.size_self n).trans rank
  have loc := h.address (off := 359) (by decide)
  have addr : SpineRise.address x.d n (RiseLoop.header (pc+285)+70) ≤ 3*b+16 := by
    rw [SpineRise.address_eq]
    change (H+14).size + n.size + (pc+359).size + 16 ≤ _
    have := h.heap
    omega
  exact Nat.add_le_add (charge_mono addr width count)
    (Nat.add_le_add (Nat.add_le_add_left (h.address (off := 361) (by decide)) _) rn)

theorem jump_le (h : Sizes D H pc grow b) {addr : ℕ} (pos : addr.size ≤ b) (g a unit : ℕ) :
    branchFee addr (RiseLoop.cursorBits (desc D H g a) unit) ≤ jump b + unit := by
  have first := first_bits h g a
  change 9 + addr.size + max (desc D H g a).firstFree.size unit ≤ _
  unfold jump
  omega

/-- The first test after the last pop is charged even when there are no
auxiliary requests at all. The body length is the installed image length. -/
theorem rise_le (e : Entry D H g a s) (h : Sizes D H pc grow b) (unit : ℕ) :
    RiseLoop.cost (desc D H g a) AuxRequest.body unit (pc+285) ≤ rise b + (2*b+1)*unit := by
  let x := desc D H g a
  have init : RiseLoop.bootCost x.firstFree ≤ LayerPrice.move 4 (b+5) :=
    (ScheduleRAM.budget_mono (n := 4) (first_bits h g a)).2
  have back : (RiseLoop.header (pc+285)).size ≤ b := h.address (off := 289) (by decide)
  have exit : (RiseLoop.donePC AuxRequest.body (pc+285)).size ≤ b := by
    rw [RiseLoop.return_address,RiseLoop.program_length,AuxRequest.length]
    exact h.address (off := 5437) (by decide)
  have read := scan_le e h
  have turn : RiseLoop.turnCost x unit (pc+285) ≤ scan b + (unit + (jump b + unit)) :=
    Nat.add_le_add read (Nat.add_le_add_left (jump_le h back g a unit) _)
  have stop : RiseLoop.finishCost x AuxRequest.body unit (pc+285) ≤ scan b + (jump b + unit) :=
    Nat.add_le_add read (jump_le h exit g a unit)
  apply (RiseLoop.cost_le ..).trans
  apply (Nat.add_le_add (Nat.add_le_add init (Nat.mul_le_mul h.rank turn)) stop).trans
  unfold rise
  exact le_of_eq (by ring)

theorem exit_width (e : Entry D H g a s) (h : Sizes D H pc grow b) :
    DownStart.layerWidth n (pick D).index (ceiling D H g a grow) g a D.d D.a
      (Twice.inputDen D.A D.t) ≤ exitWidth b := by
  have old : H.size ≤ b := (Nat.size_le_size (Nat.le_add_right ..)).trans h.heap
  have pack : g.size ≤ b :=
    (Nat.size_le_size ((Nat.le_add_right ..).trans e.lay.stop)).trans old
  have cache : a.size ≤ b :=
    (Nat.size_le_size ((Nat.le_add_right ..).trans e.extent)).trans old
  have split : D.d.size ≤ b :=
    (D.word_fit (x := D.d) (by simp [Data.words])).trans h.words
  have cap : D.a.size ≤ b :=
    (D.word_fit (x := D.a) (by simp [Data.words])).trans h.words
  have rank := (Setup.size_self n).trans h.rank
  have idx := (Setup.size_self _).trans (pick_le e h.rank)
  have den := h.den
  have cursor := ceiling_bits h g a
  rw [DownStart.layerWidth,exitWidth,Nat.pow_eq]
  omega

theorem exit_le (e : Entry D H g a s) (h : Sizes D H pc grow b) :
    exitFee D H g a (ceiling D H g a grow) (pc+5437) ≤ leave b := by
  have address : (max (H+14) (pc+5437+22)).size ≤ b := by
    rcases max_choice (H+14) (pc+5437+22) with eq|eq <;> rw [eq]
    · exact h.heap
    · exact h.site
  exact charge_mono address (exit_width e h) le_rfl

/-- Sharp separation before rounding. Only the first power of the
invocation fee occurs, including inside the jumps. -/
theorem price_linear (e : Entry D H g a s) (h : Sizes D H pc grow b) (unit : ℕ) :
    price D H g a unit grow pc ≤ overhead b + (2*b+1)*unit := by
  apply (Nat.add_le_add (Nat.add_le_add (first_le e h) (rise_le e h unit)) (exit_le e h)).trans
  unfold overhead
  omega

theorem price_le (e : Entry D H g a s) (h : Sizes D H pc grow b) (U : ℕ) :
    price D H g a (fee n D.d b U) grow pc ≤ listFee n D.d b U := by
  apply (price_linear e h _).trans
  rw [listFee,listScalar,Nat.mul_add,fee,Nat.mul_left_comm (2*b+1)]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _

#print axioms down
#print axioms scan
#print axioms rise
#print axioms leave
#print axioms listScalar
#print axioms listFee
#print axioms first_le
#print axioms scan_le
#print axioms rise_le
#print axioms exit_le
#print axioms price_linear
#print axioms price_le

end CVPRelease.AuxLedger
