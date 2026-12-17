import ExactCVP.ReleaseDualDedup
import ExactCVP.ReleaseGroupBuild
import ExactCVP.ReleaseOnlineKeys

/-! # Persistent parameters and the fixed group loader -/

namespace CVPRelease.GroupLoad

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt FitsTable)
open Split (IntTable)
open LabelMaterial (Pairs IdsAt idTable mids deltas)
open Spec (Coeff)
open Twice (Pair Cleared keepRows selectPairs)
open TileRows (chosen)
open DualDedup (Before sliceIDs sourceWidth pipelineWindow pipelineWrites pipelineTicks finish advance)
open DedupPayload (dataWidth)

/-- The five input addresses and the reusable workspace boundary. -/
structure Bases where
  sorted : ℕ
  desc : ℕ
  pairs : ℕ
  mid : ℕ
  delta : ℕ
  F : ℕ

/-- No register outside this interval is part of the entry convention. -/
structure Bank (b : Bases) (r m j : ℕ) (s : Memory) : Prop where
  dim : s 165 = (m : ℤ)
  count : s 166 = (r : ℤ)
  sorted : s 167 = (b.sorted : ℤ)
  desc : s 168 = (b.desc : ℤ)
  pairs : s 169 = (b.pairs : ℤ)
  mid : s 170 = (b.mid : ℤ)
  delta : s 171 = (b.delta : ℤ)
  index : s 172 = (j : ℤ)
  free : s 173 = (b.F : ℤ)

/-- Read-only aliases are allowed. Only the live descriptors are required. -/
structure Space (b : Bases) (r g m : ℕ) : Prop where
  sorted : Before b.F b.sorted r
  desc : Before b.F b.desc (2*g)
  pairs : Before b.F b.pairs (r*2)
  mid : Before b.F b.mid (r*m)
  delta : Before b.F b.delta (r*m)

def Bases.slice (b : Bases) (r m : ℕ) : GroupSlice.Bases :=
  ⟨b.mid, b.delta, b.pairs, b.sorted, b.desc, b.F, b.F+r*m, b.F+r*m+r*m⟩

/-- Entry to the two independent scans, after reserving full gather capacities. -/
def Bases.work (b : Bases) (r m : ℕ) := b.F+r*m+r*m+r*2

/-- Register 234 supplies zero for the nine copies, then holds the row
capacity, ID capacity and final free pointer. No indirect memory access occurs. -/
def loadOps : Ops :=
  [.const r[234] 0,
   .add r[201] r[167] r[234], .add r[204] r[168] r[234],
   .add r[209] r[172] r[234], .add r[210] r[165] r[234],
   .add r[221] r[166] r[234], .add r[224] r[169] r[234],
   .add r[229] r[170] r[234], .add r[230] r[171] r[234],
   .add r[231] r[173] r[234], .mul r[234] r[221] r[210],
   .add r[232] r[231] r[234], .add r[233] r[232] r[234],
   .add r[234] r[221] r[221], .add r[234] r[233] r[234]]

def loadRegs : Finset ℕ := {201,204,209,210,221,224,229,230,231,232,233,234}

def groupLoad : Text := .seq (block loadOps) DualDedup.pipeline
def program (pc : ℕ) : Program := fragment ctl (lowered groupLoad) pc

theorem clean : coinFree (lowered groupLoad) = true :=
  coinFree_seq rfl DualDedup.pipeline_clean

theorem size : (lowered groupLoad).size = 779 := rfl

theorem program_length (pc : ℕ) : (program pc).length = 779 := by
  rw [program, LinftySVP.Algorithm.Structured.fragment_length, size]

variable {W : Window} {b : Bases} {r g m n u j k i a : ℕ} {s v z : Memory}
  {raw : List (Pair n)} {p : Pairs raw.length u} {A : IntTable u n}
  {C : Cleared m n} {h d : Coeff n} {P : Program} {t q : State}

theorem Space.high (l : Space b r g m) : 256 < b.F :=
  l.sorted.high.trans_le ((Nat.le_add_right ..).trans l.sorted.bound)

theorem Space.work_le (l : Space b r g m) : b.work r m ≤ 4*b.F := by
  have := l.mid.bound
  have := l.pairs.bound
  unfold Bases.work
  omega

theorem Space.layout (l : Space b r g m) (room : b.work r m ≤ W.hi) :
    GroupSlice.Layout W (b.slice r m) r g m r := by
  have := l.high
  have := l.mid.bound
  have := l.delta.bound
  have := l.sorted.bound
  have := l.pairs.bound
  have := l.desc.bound
  unfold Bases.work at room
  refine ⟨⟨l.mid.high, ?_⟩, ⟨l.delta.high, ?_⟩, ⟨l.pairs.high, ?_⟩,
    ⟨l.sorted.high, ?_⟩, ⟨l.desc.high, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [Finset.disjoint_left, GroupSlice.sources, GroupSlice.outputs,
      Bases.slice, Finset.mem_union, mem_rg]
    intros
    omega

theorem Space.dual (l : Space b r g m) (le : k ≤ r) :
    let B := b.slice r m
    DualDedup.Layout B.outW B.outZ B.outIDs (b.work r m) k m := by
  have := l.high
  have := Nat.mul_le_mul_right m le
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [Bases.slice, Bases.work] <;> omega

theorem loadRegs_range (hi : i ∈ loadRegs) : 200 ≤ i ∧ i < 256 := by
  simp only [loadRegs, Finset.mem_insert, Finset.mem_singleton] at hi
  omega

theorem Bank.keep (a : Bank b r m j s)
    (fr : ∀ i, 165 ≤ i → i ≤ 173 → v i = s i) : Bank b r m j v := by
  constructor <;> rw [fr _ (by decide) (by decide)]
  exacts [a.dim, a.count, a.sorted, a.desc, a.pairs, a.mid, a.delta, a.index, a.free]

#print axioms loadOps
#print axioms groupLoad
#print axioms program
#print axioms Space.layout
#print axioms Space.dual
#print axioms program_length

end CVPRelease.GroupLoad
