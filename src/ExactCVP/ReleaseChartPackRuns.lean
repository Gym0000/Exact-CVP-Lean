import ExactCVP.ReleaseChartPackEntry

/-! # The complete fixed text and its exact memory interface -/

namespace CVPRelease.ChartPack

open LinftySVP.Algorithm (Memory bits addressBits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LevelReuse (Cache)
open Edge (ExactRun)

variable {d r c : ℕ} {a : Plan d r c} {C : Cache (15*d+r)} {W : Window}
    {s u : Memory}

def publishOps : Ops :=
  [.const r[20] 0, .add r[157] r[252] r[20], .add r[158] r[254] r[20],
   .add r[113] r[251] r[251], .add r[113] r[157] r[113]]
def publication : Finset ℕ := {20,113,157,158}
def text : Text := .seq entryText (.seq VarianceRAM.text (block publishOps))
def image (pc : ℕ) : Program := fragment ctl (lowered text) pc
def ticks (a : Plan d r c) (C : Cache (15*d+r)) :=
  entryTicks a + (VarianceRAM.ticks c (a.H C)+5)
def writes (a : Plan d r c) :=
  entryWrites a ∪ (varianceArea a.pairs c ∪ publication)

theorem clean : coinFree (lowered text) = true := rfl
theorem text_size : (lowered text).size = 231 := rfl
theorem image_length (pc : ℕ) : (image pc).length = 231 := by
  rw [image,LinftySVP.Algorithm.Structured.fragment_length,text_size]

def Plan.stride (a : Plan d r c) (C : Cache (15*d+r)) :=
  ScalarBounds.tapeBound ((a.fields C).peak c) a.precision

abbrev ScanResult (a : Plan d r c) (C : Cache (15*d+r)) :=
  VarianceRAM.Output (a.fields C) a.bases (a.H C) a.precision

structure Published (a : Plan d r c) (C : Cache (15*d+r)) (s : Memory) : Prop where
  ptr : s 157 = (a.pairs : ℤ)
  stride : s 158 = (a.stride C : ℤ)
  next : s 113 = (a.next : ℤ)

structure Output (a : Plan d r c) (C : Cache (15*d+r)) (s : Memory) : Prop
    extends Copied a C s, Published a C s where
  base : s 155 = (a.F : ℤ)
  scan : ScanResult a C s
  fit : (a.fields C).fieldBits ≤ a.H C

theorem publish_run (a : Plan d r c) (C : Cache (15*d+r)) (got : ScanResult a C s) :
    Runs (a.window C) (block publishOps) s 5 publication (Published a C) := by
  have room := (a.layout C).room
  have top := a.top C
  unfold Plan.next at top
  have ptr : s 252 = (a.pairs : ℤ) := got.input.dst
  have cnt := got.input.cut
  have bp := CenterRAM.addrWord (W:=a.window C) (show a.pairs ≤ (a.window C).hi by omega)
  have bc := CenterRAM.addrWord (W:=a.window C) (a.layout C).cut
  have b2 : bits ((c : ℤ)+c) ≤ ((a.window C).env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have bs := got.sizes.2.2.1.trans (a.layout C).word
  have cost : s 254 = (a.stride C : ℤ) := got.stride
  refine Runs.block publishOps ?_ ?_ ⟨?_,?_,?_⟩
  · simp [publishOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,cnt,ptr,bs]
    omega
  · simp [publishOps,publication,writesIn,Named.Op.lower,writeAddress]
  all_goals simp [publishOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,cnt,ptr,cost,
    Plan.next,two_mul]

theorem scan_keep (got : ScanResult a C s) (fr : SameOutside publication s u) :
    ScanResult a C u := by
  have sub : publication ⊆ VarianceRAM.writes a.bases.qs c := by
    intro i
    simp only [publication,Finset.mem_insert,Finset.mem_singleton,VarianceRAM.mem_writes]
    omega
  refine ⟨⟨?_,⟨(fr _ (by decide)).trans got.prog.index,(fr _ (by decide)).trans got.prog.counter,
    (fr _ (by decide)).trans got.prog.peak,got.prog.small⟩⟩,
    got.input.frame a.separate (fr.mono sub),(fr _ (by decide)).trans got.stride,
    (fr _ (by decide)).trans got.total⟩
  intro i j
  have := a.separate.qsHigh
  refine (fr _ ?_).trans (got.pairs i j)
  simp only [publication,Finset.mem_insert,Finset.mem_singleton]
  omega

theorem finish {v : Memory} (h : Entry a C s)
    (fr : SameOutside (varianceArea a.pairs c) s v) (got : ScanResult a C v)
    (pub : SameOutside publication v u) (result : Published a C u) : Output a C u := by
  have both := frame_union_trans fr pub
  have high := a.front
  have ph : 256 < a.pairs := a.separate.qsHigh
  refine ⟨h.toCopied.keep both ?_,result,(both _ ?_).trans h.published,
    scan_keep got pub,h.fit⟩
  · intro i lo hi
    simp only [Finset.mem_union,mem_variance,publication,Finset.mem_insert,
      Finset.mem_singleton,Plan.pairs]
    omega
  · simp only [Finset.mem_union,mem_variance,publication,Finset.mem_insert,Finset.mem_singleton]
    omega

/-- Neither scratch registers nor destination words have entry conditions.
The result is independent of the choice of a subsequent matrix. -/
theorem runs (h : Input a C s) :
    Runs (a.window C) text s (ticks a C) (writes a) (Output a C) := by
  apply (entry_runs h).seq
  intro u _ start
  apply (variance_runs (a.layout C) start.source start.fit).seq
  intro v fr got
  exact (publish_run a C got).result fun _ pub out => finish start fr got pub out

#print axioms text
#print axioms image
#print axioms ticks
#print axioms runs

end CVPRelease.ChartPack
