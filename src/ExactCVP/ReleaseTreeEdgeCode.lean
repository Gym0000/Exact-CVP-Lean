import ExactCVP.ReleaseTreeEdgeFrame

/-! # One fixed image and its caller interface -/

namespace CVPRelease.TreeEdge

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPRelease.Flow (Segment Exit)
open LeafBatch (Job Row Route)
open FlagImage (Stage)
open CVP.IntegerAveraging (Vec)

variable {d r D c : ℕ} {J : Job d r D c} {P : Program} {s z : State}

/-- Physical parameters kept by the caller in addition to the leaf job. -/
structure Args where
  j : ℕ
  mat : ℕ
  B : ℕ
  prior : ℕ
  acc : ℕ
  remaining : ℕ

/-- All eight values are read from the incoming RAM. -/
structure Bank (J : Job d r D c) (a : Args) (m : Memory) : Prop where
  dim : m 160 = d
  cols : m 161 = r
  level : m 162 = a.j
  matrix : m 163 = a.mat
  quota : m 164 = a.B
  prior : m 165 = a.prior
  acc : m 166 = a.acc
  remaining : m 167 = a.remaining

def Raw (J : Job d r D c) (a : Args) (m : Memory) : Prop :=
  ∀ (i : Fin (15*d)) (k : Fin r), m (a.mat+i.val*r+k.val) = (J.q.M i k).val

def floorAddr (J : Job d r D c) := min J.a.src J.a.vec

structure Layout (J : Job d r D c) (a : Args) : Prop where
  high : 256 < a.mat
  below : a.mat+15*d*r ≤ floorAddr J

structure Input (J : Job d r D c) (a : Args) (m : Memory) : Prop where
  leaf : J.Input m
  bank : Bank J a m
  raw : Raw J a m

/-- Caller counters in the append convention after the transfer. -/
structure AppendRegs (a : Args) (m : Memory) : Prop where
  cap : m 116 = a.B
  prior : m 117 = a.prior
  acc : m 118 = a.acc
  remaining : m 119 = a.remaining

/-- Copy the old count and base before replacing either one. The
producer's exhausted counter is the zero operand until the last add. -/
def ops : Ops :=
  [.add r[103] r[100] r[101], .add r[104] r[102] r[101],
   .add r[100] r[160] r[101], .add r[102] r[162] r[101],
   .add r[105] r[163] r[101], .add r[113] r[219] r[101],
   .add r[116] r[164] r[101], .add r[117] r[165] r[101],
   .add r[118] r[166] r[101], .add r[119] r[167] r[101],
   .add r[101] r[161] r[101]]

def adapter := block ops
def regs := rg 100 6 ∪ ({113} : Finset ℕ) ∪ rg 116 4
def program : Text := .seq LeafBatch.text (.seq adapter RouteBatch.online)
def image (pc : ℕ) : Program := fragment ctl (lowered program) pc

theorem adapter_size : (lowered adapter).size = 11 := rfl
theorem size : (lowered program).size = 1608 := rfl
theorem image_length (pc : ℕ) : (image pc).length = 1608 := by
  rw [image,LinftySVP.Algorithm.Structured.fragment_length,size]

theorem sites {pc : ℕ} (code : At P pc (image pc)) :
    At P pc (LeafBatch.image pc) ∧
    At P (pc+565) (TapeRAM.image adapter (pc+565)) ∧
    At P (pc+576) (RouteBatch.onlineCode (pc+576)) ∧
    At P (pc+597) (TapeRAM.image TapeRAM.tapeText (pc+597)) ∧
    At P (pc+664) (PeelRAM.code (pc+664)) :=
  ⟨code.first,code.second.first,code.second.second,code.second.second.first.first.second,
    code.second.second.second⟩

def batch (J : Job d r D c) (a : Args) (xs : List (Row (15*d+r))) : RouteBatch.Batch :=
  ⟨d,r,a.j,xs.length,xs.get,J.q.M,J.dst,a.mat,J.stop,a.B⟩

variable {a : Args} {xs : List (Row (15*d+r))} {m v : Memory} {q : ℕ}

theorem floor_le (h : J.Layout) : floorAddr J ≤ J.dst :=
  (min_le_left ..).trans ((Nat.le_add_right ..).trans h.tape)

theorem stop_high (h : J.Layout) : 258 ≤ J.stop := by
  have := h.first.reader.sumsHigh
  have := h.sums
  have := J.q.pos
  unfold Job.stop Job.ptr
  omega

theorem valid (h : J.Layout) (g : Layout J a) (len : xs.length = J.k) :
    RouteBatch.Valid (batch J a xs) := by
  refine ⟨stop_high h,h.high,g.high,?_,g.below.trans ((floor_le h).trans (Nat.le_add_right ..))⟩
  change J.dst + xs.length*(15*d+r) ≤ J.stop
  rw [len]
  exact le_rfl

theorem Raw.keep (h : Raw J a m) (g : Layout J a)
    (fr : ∀ i, 256 < i → i < floorAddr J → v i = m i) : Raw J a v := by
  intro i k
  have := Edge.flat_bound i k
  have := g.high
  have := g.below
  exact (fr _ (by omega) (by omega)).trans (h i k)

theorem mark_away (b : J.Layout) (hi : 256 < q) (lo : q < floorAddr J) :
    q ∉ markWrites J 0 J.k := by
  have := lo.trans_le (floor_le b)
  simp only [markWrites,Finset.mem_sdiff,LeafBatch.area,Finset.mem_union,mem_rg,J.ptr_zero]
  unfold floorAddr at lo
  omega

theorem bank_after (b : J.Layout) (h : Bank J a s.mem)
    {x : Exit (List (Row (15*d+r)))} (hist : LeafBatch.History J P s x) :
    Bank J a x.state.mem := by
  have keep (i : ℕ) (hi : 111 ≤ i) (lo : i < 200) : x.state.mem i = s.mem i :=
    route_frame (producer_route b hist) i
      (fun hit => (Finset.mem_sdiff.mp hit).2 (mem_rg.mpr ⟨hi,lo⟩))
  constructor
  all_goals rw [keep _ (by decide) (by decide)]
  exact h.dim
  exact h.cols
  exact h.level
  exact h.matrix
  exact h.quota
  exact h.prior
  exact h.acc
  exact h.remaining

theorem mem_regs : q ∈ regs ↔ 100 ≤ q ∧ q ≤ 105 ∨ q = 113 ∨ 116 ≤ q ∧ q ≤ 119 := by
  simp only [regs,Finset.mem_union,Finset.mem_singleton,mem_rg]
  omega

#print axioms ops
#print axioms adapter
#print axioms program
#print axioms image
#print axioms batch
#print axioms sites
#print axioms valid
#print axioms bank_after

end CVPRelease.TreeEdge
