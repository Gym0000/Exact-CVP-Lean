import ExactCVP.ReleaseEmitPairsResult

/-!
# Prefix reads, writes and protected cells

The read set consists of the supplied triples and the specific route and
coefficient words named by them. The proof applies to direct operands too.
-/

namespace CVPRelease.EmitPairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVP.IntegerAveraging Chronology
open Edge (Log Observed ExactRun loopLog)
open Chunks (Access blockLog indirect)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {W : Window} {m v : Mem} {p : Bases} {u n h w b D q : ℕ}
    {X : Fin u → Vec n} {R : Fin u → ℕ} {hs : List (Hit u)}
    {P : LinftySVP.Algorithm.Program} {s : LinftySVP.Algorithm.State}

def Requested (p : Bases) (n : ℕ) (hs : List (Hit u)) (q : ℕ) : Prop :=
  ∃ i : Fin hs.length, let t := hs.get i
    q = p.hits+3*i.val ∨ q = p.hits+3*i.val+1 ∨ q = p.hits+3*i.val+2 ∨
    q = p.r+t.1.val ∨ ∃ j : Fin n,
      q = p.x+t.2.1.val*n+j.val ∨ q = p.x+t.2.2.val*n+j.val

theorem requested_of_read {z : ℤ} (i : Fin hs.length)
    (mem : Access.read q z ∈ hitIO p X R D i.val (hs.get i)) : Requested p n hs q := by
  refine ⟨i, ?_⟩
  rw [hitIO, List.mem_append] at mem
  rcases mem with head | coords
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Access.read.injEq,
      reduceCtorEq] at head
    exact head.elim (fun h => Or.inl h.1) (fun h => Or.inr
      (h.elim (fun a => Or.inl a.1) (fun a => Or.inr
        (a.elim (fun b => Or.inl b.1) (fun b => Or.inr (Or.inl b.1))))))
  · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp coords
    simp only [coordinateIO, List.mem_cons, List.not_mem_nil, or_false, Access.read.injEq,
      reduceCtorEq] at hj
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj.imp And.left And.left⟩)))

/-- Every high operand comes from the entry memory and from an actual
event. This includes store pointers, branches and direct arithmetic. -/
def ReadBound (P : LinftySVP.Algorithm.Program) (s : LinftySVP.Algorithm.State)
    (p : Bases) (n : ℕ) (hs : List (Hit u)) : Prop :=
  AtSteps P (ticks n hs.length) s (fun a op => ∀ q ∈ Burst.readCells a op, 256 < q →
    Requested p n hs q ∧ a q = s.mem q ∧ q ∉ outputs p n hs.length)

theorem read_bound (lay : Layout W p u n hs.length) (data : Input p X R hs D s.mem)
    (fit : Widths w b X R)
    (path : Trace W emitPairs s.mem v (ticks n hs.length) (writes p n hs.length)
      (schedule p X R hs D))
    (live : s.halted = false) (code : LinftySVP.Algorithm.Structured.At P s.pc (program s.pc)) :
    ReadBound P s p n hs := by
  intro j hj y hy _ op fetch q hq high
  obtain ⟨_, instr, fetched, account⟩ := path.reads P s rfl live code j hj y hy
  obtain rfl := Option.some.inj (fetched.symm.trans fetch)
  have inLog : j < (schedule p X R hs D).length := by rw [path.length]; exact hj
  have seen := path.observed P s rfl live code j inLog y hy
  rw [fetched, account q hq high] at seen
  obtain ⟨safe, i, hit⟩ := schedule_allowed lay data fit _ (List.getElem_mem inLog) _ seen.symm
  exact ⟨requested_of_read i hit, safe.2.2.2.2.1.symm, safe.2.2.2.1⟩

/-- No other high cell can even occur among the operands or destinations
of an executed instruction. -/
theorem ReadBound.untouched (reads : ReadBound P s p n hs)
    (bound : WritePrefix P s (ticks n hs.length) (writes p n hs.length))
    (high : 256 < q) (unused : ¬Requested p n hs q) (outside : q ∉ outputs p n hs.length) :
    AtSteps P (ticks n hs.length) s (fun a op => q ∉ memoryAddresses a op) := by
  intro j hj y hy live op fetch hit
  rcases Burst.address_read_or_written _ _ _ hit with read | write
  · exact unused (reads j hj y hy live op fetch q read high).1
  · have mem := bound j hj y hy live op fetch q write
    rw [writes, Finset.mem_union, mem_regs] at mem
    exact outside (mem.resolve_left (by omega))

/-- The final frame also holds in every transient support state. -/
structure Preserved (p : Bases) (u n h : ℕ) (m v : Mem) : Prop where
  frame : SameOutside (writes p n h) m v
  sources : ∀ q ∈ EmitPairs.sources p u n h, v q = m q
  high : ∀ q, 256 < q → q ∉ outputs p n h → v q = m q
  descriptors : ∀ q, 34 ≤ q → q < 256 → v q = m q

theorem preserved (lay : Layout W p u n h) (fr : SameOutside (writes p n h) m v) :
    Preserved p u n h m v := by
  refine ⟨fr, fun _ hq => fr _ (lay.protected hq), ?_, fun _ lo hi => fr _ (lay.reg lo hi)⟩
  intro a high free
  exact fr a (by rw [writes, Finset.mem_union, mem_regs]; exact not_or.mpr ⟨by omega, free⟩)

theorem output_size (lay : Layout W p u n h) : (outputs p n h).card = h*n+h := by
  rw [outputs, Finset.card_union_of_disjoint lay.dest]
  simp [rg, Nat.card_Ico]

theorem writes_size (lay : Layout W p u n h) : (writes p n h).card = 15 + (h*n+h) := by
  have disj : Disjoint regs (outputs p n h) := by
    apply Finset.disjoint_left.mpr
    intro a low out
    have := (lay.dst out).1
    rw [mem_regs] at low
    omega
  rw [writes, Finset.card_union_of_disjoint disj, output_size lay]
  rfl

#print axioms read_bound
#print axioms ReadBound.untouched

end CVPRelease.EmitPairs
