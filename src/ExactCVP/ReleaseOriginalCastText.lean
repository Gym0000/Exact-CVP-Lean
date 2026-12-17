import ExactCVP.ReleaseOriginalCastPath

/-!
# The deterministic text at the head of LayerTables.original

Compile the existing scale, transfer, weight, chart and publication
fragments together. The exact image ends just before the random dispatch.
-/
namespace CVPRelease.OriginalCast

open LinftySVP.Algorithm (Program State Memory)
open LinftySVP.Algorithm.Structured (At fragment SameOutside fragment_seq)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open EndLeaf (short_at)
open Spec (Basis Coeff)
open GramRebase (cache Represents)
open GramCore (Data Column)
open ForestArgs (Args)
open PickScan (Fraction)
open LayerTables (wire bump plan Context)

def loadText : Text := .seq LayerScale.text (copyText LayerScale.load)
def weightText : Text := .seq loadText WeightFrame.text
def chartText : Text := .seq (copyText wire) ChartPack.text
def tablesText : Text := .seq weightText chartText
def prefixText : Text := .seq tablesText (copyText bump)

theorem seq_image (T U : Text) (pc : ℕ) :
    fragment ctl (lowered (.seq T U)) pc =
      fragment ctl (lowered T) pc ++ fragment ctl (lowered U) (pc+(lowered T).size) :=
  fragment_seq ..

theorem load_image (pc : ℕ) :
    fragment ctl (lowered loadText) pc = LayerScale.pre pc := by
  rw [loadText,seq_image]
  rfl

theorem weight_image (pc : ℕ) :
    fragment ctl (lowered weightText) pc = LayerWeight.program pc := by
  rw [weightText,seq_image,load_image]
  rfl

theorem tables_image (pc : ℕ) :
    fragment ctl (lowered tablesText) pc = LayerTables.program pc := by
  rw [tablesText,seq_image,weight_image,chartText,seq_image]
  rfl

theorem prefix_image (pc : ℕ) :
    fragment ctl (lowered prefixText) pc = LayerTables.prefixCode pc := by
  rw [prefixText,seq_image,tables_image]
  rfl

theorem prefix_size : (lowered prefixText).size = 760 := by
  rw [← LinftySVP.Algorithm.Structured.fragment_length ctl _ 0, prefix_image,
    LayerTables.prefix_length]

theorem original_image (pc : ℕ) : LayerTables.original pc =
    fragment ctl (lowered prefixText) pc ++ ForestSwitch.program true (pc+760) := by
  rw [prefix_image]
  rfl

def loadWrites := LayerScale.writes ∪ Transfers.touched LayerScale.load

def weightWrites (f m l k N : ℕ) := loadWrites ∪ WeightFrame.writes f m l k N

variable {m l k g ch G : ℕ} {x : Args} {p : Fraction} {q : ℚ}
  {s v : State} {X : Data m l} {y : Column m} {D : ℤ}
  {xs : List (Coeff (l-k))} {A : Basis m l} {t : Fin m → ℚ}

theorem load_returns (h : LayerScale.Feed x X y D g ch k xs p s) :
    Returns loadText loadWrites s.mem := by
  obtain ⟨v,path,_,fr,wr⟩ := LayerScale.exact_run h.valid h.input h.num h.den
  have first : Path LayerScale.text LayerScale.writes s.mem v := ⟨_,_,path,fr,wr⟩
  exact first.thenRun (copy_returns LayerScale.load
    (by simp [Transfers.valid, LayerScale.load, Transfers.dest, Transfers.src, List.nodup_cons]) v)

theorem weight_returns (h : LayerScale.Feed x X y D g ch k xs p s)
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (pos : 0 < q) (eq : (p.num:ℚ)/p.den = q) :
    Returns weightText (weightWrites x.f m l k xs.length) s.mem := by
  obtain ⟨v,mv,pc,ready⟩ := LayerScale.prepare h (short_at _ _)
  have first := (load_returns h).path (load_image _) h.live mv
    (by rw [LayerScale.pre_length,pc])
  have positive := (LayerWeight.level ready.value pos eq).2.1
  exact first.thenRun (returns_of_runs (WeightFrame.of_input h.layout ready.weight rep full
    h.cut (fun _ => positive)))

section Layer

variable {X : Data m (15*x.d+x.tail)} {xs : List (Coeff (15*x.d+x.tail-k))}
    {A : Basis m (15*x.d+x.tail)}

def prefixWrites (x : Args) (p : Fraction) (G N m k : ℕ) (h : Context x p G N m k) :=
  (weightWrites x.f m (15*x.d+x.tail) k N ∪
    (Transfers.touched wire ∪ ChartPack.writes (plan x p G N m k h))) ∪ Transfers.touched bump

theorem chart_returns (h : Context x p G xs.length m k)
    (stored : LayerWeight.Stored x X y D k xs p q s v)
    (addr : s.mem 184 = (G:ℤ)) (cells : CacheRAM.Materialized G (cache D X y) s.mem)
    (live : v.halted = false) :
    Returns chartText (Transfers.touched wire ∪ ChartPack.writes (plan x p G xs.length m k h))
      v.mem := by
  obtain ⟨u,mv,pc,_,input⟩ := LayerTables.load h stored addr cells live (short_at _ _)
  have first := copy_returns wire
    (by simp [Transfers.valid,wire,Transfers.dest,Transfers.src,List.nodup_cons]) v.mem
  have path := first.path (code := Transfers.program wire v.pc) rfl live mv
    (by rw [LayerTables.wire_length,pc])
  exact path.thenRun (returns_of_runs (ChartPack.runs input))

theorem prefix_returns (h : Context x p G xs.length m k)
    (entry : LayerScale.Feed x X y D g ch k xs p s)
    (addr : s.mem 184 = (G:ℤ)) (cells : CacheRAM.Materialized G (cache D X y) s.mem)
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (pos : 0 < q) (eq : (p.num:ℚ)/p.den = q) :
    Returns prefixText (prefixWrites x p G xs.length m k h) s.mem := by
  obtain ⟨v,mv,pc,stored⟩ := LayerWeight.execute entry rep full pos eq (short_at _ _)
  have first := (weight_returns entry rep full pos eq).path (weight_image _) entry.live mv
    (by rw [LayerWeight.length,pc])
  obtain ⟨u,last⟩ := chart_returns h stored addr cells mv.live
  exact (first.join last).thenRun (copy_returns bump
    (by simp [bump,Transfers.valid,Transfers.dest,Transfers.src]) u)

/-- All deterministic stores stay in the temporary bank or the single
shared allocation. Register 148 is excluded even at intermediate ticks. -/
theorem prefix_subset (h : Context x p G xs.length m k) :
    prefixWrites x p G xs.length m k h ⊆ changes x.f (plan x p G xs.length m k h).next := by
  let a := plan x p G xs.length m k h
  have high := h.high
  have floor : x.f ≤ a.F := Nat.le_add_right ..
  have top : WeightFrame.frontier x.f m (15*x.d+x.tail) k xs.length ≤ a.next := a.front_le
  intro i hi
  change i ∈ changes x.f a.next
  simp only [changes, Finset.mem_union, Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]
  simp only [prefixWrites,weightWrites,loadWrites,Finset.mem_union] at hi
  rcases hi with (((scale | load) | weights) | (copies | chart)) | pub
  · rw [LayerScale.mem_writes] at scale
    omega
  · simp [Transfers.touched, Transfers.writes, Transfers.dest, LayerScale.load] at load
    omega
  · rw [WeightFrame.mem_writes] at weights
    omega
  · simp [Transfers.touched, Transfers.writes, Transfers.dest, wire] at copies
    omega
  · change i ∈ ChartPack.writes a at chart
    by_cases big : 256 < i
    · obtain ⟨lo,up⟩ := (ChartPack.high_iff big).mp chart
      exact .inr ⟨floor.trans lo,up⟩
    · have ne : i ≠ 148 := by
        intro e
        subst i
        exact ChartPack.reserved (by decide) (by decide) (by decide) (by decide) (by decide) chart
      exact .inl ⟨ne,by omega⟩
  · simp [Transfers.touched, Transfers.writes, Transfers.dest, bump] at pub
    omega

end Layer

#print axioms prefixText
#print axioms prefix_image
#print axioms prefix_returns
#print axioms prefix_subset
end CVPRelease.OriginalCast
