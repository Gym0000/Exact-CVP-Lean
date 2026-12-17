import ExactCVP.ReleaseLayerPriceRate

/-! # The fixed structured text and its exact placement in the existing path -/

namespace CVPRelease.LayerPrice

open LinftySVP.Algorithm (Program State Memory run run_add)
open LinftySVP.Algorithm.Structured (At fragment fragment_seq SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives (coinFree)
open LayerTables (wire bump prefixCode)
open FlagImage (Local)

def transfer (links : List Transfers.Link) : Text := block (Transfers.ops links)
def initial : Text := .seq LayerScale.text (transfer LayerScale.load)
def buildWeights : Text := .seq initial WeightFrame.text
def buildChart : Text := .seq (transfer wire) ChartPack.text
def tables : Text := .seq buildWeights buildChart

/-- The last two instructions materialize the new frontier in register 146. -/
def text : Text := .seq tables (transfer bump)

def image (t : Text) (pc : ℕ) := fragment ctl (lowered t) pc

theorem image_seq (a b : Text) (pc : ℕ) :
    image (.seq a b) pc = image a pc ++ image b (pc+(lowered a).size) :=
  fragment_seq ..

theorem initial_eq (pc : ℕ) : image initial pc = LayerScale.pre pc := image_seq ..

theorem weights_eq (pc : ℕ) : image buildWeights pc = LayerWeight.program pc := by
  rw [buildWeights, image_seq, initial_eq]
  rfl

theorem chart_eq (pc : ℕ) : image buildChart pc = LayerTables.suffix pc := image_seq ..

theorem tables_eq (pc : ℕ) : image tables pc = LayerTables.program pc := by
  rw [tables, image_seq, weights_eq, chart_eq]
  rfl

theorem image_eq (pc : ℕ) : image text pc = prefixCode pc := by
  rw [text, image_seq, tables_eq]
  rfl

theorem size : (lowered text).size = 760 := by
  have len := LayerTables.prefix_length 0
  rwa [← image_eq, image, LinftySVP.Algorithm.Structured.fragment_length] at len

theorem clean : coinFree (lowered text) = true :=
  coinFree_seq (coinFree_seq (coinFree_seq (coinFree_seq rfl rfl) WeightFrame.clean)
    (coinFree_seq rfl ChartPack.clean)) rfl

/-- The exact write sets of each piece, including the compiler control word. -/
def initialWrites := LayerScale.writes ∪ Transfers.touched LayerScale.load
def weightWrites (f m l k N : ℕ) := initialWrites ∪ WeightFrame.writes f m l k N
def chartWrites {d r k : ℕ} (a : ChartPack.Plan d r k) :=
  Transfers.touched wire ∪ ChartPack.writes a

variable {x : ForestArgs.Args} {p : PickScan.Fraction} {G m k N : ℕ}

def tableWrites (h : LayerTables.Context x p G N m k) :=
  weightWrites x.f m (15*x.d+x.tail) k N ∪ chartWrites (LayerTables.plan x p G N m k h)

def writes (h : LayerTables.Context x p G N m k) := tableWrites h ∪ Transfers.touched bump

theorem high_iff (h : LayerTables.Context x p G N m k) {i : ℕ} (hi : 256 < i) :
    i ∈ writes h ↔ x.f ≤ i ∧ i < (LayerTables.plan x p G N m k h).next := by
  let a := LayerTables.plan x p G N m k h
  have first : x.f ≤ a.F := Nat.le_add_right ..
  have last := a.front_le
  have weight : i ∈ WeightFrame.writes x.f m (15*x.d+x.tail) k N ↔ x.f ≤ i ∧ i < a.F := by
    rw [WeightFrame.mem_writes]
    change _ ↔ x.f ≤ i ∧ i < WeightFrame.frontier x.f m (15*x.d+x.tail) k N
    omega
  simp only [writes, tableWrites, weightWrites, initialWrites, chartWrites,
    Finset.mem_union, LayerScale.mem_writes, weight, ChartPack.high_iff hi]
  simp [Transfers.touched, Transfers.writes, Transfers.dest, LayerScale.load, wire, bump]
  dsimp only [a] at first last ⊢
  omega

#print axioms LayerTables.prefixCode
#print axioms text
#print axioms image
#print axioms image_eq
#print axioms clean
#print axioms high_iff
end CVPRelease.LayerPrice
