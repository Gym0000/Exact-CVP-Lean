import ExactCVP.ReleaseBatchPickFrame

/-! # Running the incumbent selector after the last committed reply -/
namespace CVPRelease.BatchPick
open LinftySVP.Algorithm (Program State Memory WellFormed)
open LinftySVP.Algorithm.Structured (SameOutside)
open CVPRelease.Flow (Exit)
open BatchCharge (Execution)
open Spec (Basis svpBits)
open SVPBoost (Tape)
open Split (IntTable)
open ShortestRAM (Buffers Cleared)

variable {H S : Program} {f p out d n m k T x q a buf w : ℕ} {e : ℚ}
    {s : State} {Q : Basis m n} {X : IntTable m n} {z : Exit (Tape n)}
    {μ : PMF (Exit (Tape n))}

def arena (f w m n L : ℕ) := ScoreRAM.window f (width w L) m n

/-- The first n² words of the coefficient array remain uninitialized.
Register 216 is temporarily occupied by the decoder's copy address. -/
structure Inputs (x q a buf f p w k : ℕ) (X : IntTable m n) (Q : Basis m n) (s : State) : Prop where
  args : ScoreRAM.Args x q a m n s.mem
  dest : s.mem 218 = (buf:ℤ)
  count : s.mem 219 = (k:ℤ)
  matrix : Edge.TableAt s.mem x X
  target : Edge.RowAt s.mem q (0 : Fin m → ℤ)
  mx : x+m*n ≤ a
  endZero : q+m ≤ a
  heap : a+(n+k)*n ≤ p
  bufLow : buf+n+k ≤ a
  small : Edge.FitsTable w X
  lay : Buffers (arena f w m n (svpBits Q).length) x q a buf m n k

def edits (a buf n k : ℕ) := touched ∪ ShortestRAM.writes a buf n k

def code (pc : ℕ) : Program := transfer pc ++ ShortestRAM.program (pc+3)

theorem code_length (pc : ℕ) : (code pc).length = 90 := by
  rw [code,List.length_append,transfer_length,ShortestRAM.length]

def cap (f pc w m n k L : ℕ) : Adaptive.Charge :=
  ⟨3 + ShortestRAM.ticks m n k, (ScheduleRAM.budget 3 (f.size+k.size)).time +
    (arena f w m n L).unit (pc+90)*ShortestRAM.ticks m n k⟩

theorem handoff (run : Execution H S f p out d (a+n*n) T k s Q μ)
    (h : Inputs x q a buf f p w k X Q s) (hz : z ∈ μ.support)
    (site : Guest.Placed H z.state.pc (transfer z.state.pc)) :
    ∃ u, ScheduleRAM.Return H copyOps (f.size+k.size) 3 touched z.state u ∧
      ShortestRAM.Input x q a buf X z.value u.mem := by
  obtain ⟨_,ready,_,_,stored,len,previous,_⟩ := run.valid z hz
  have l := h.lay
  have bounded : buf ≤ f := (Nat.le_add_right ..).trans l.outEnd
  obtain ⟨u,mv,dst,ct⟩ := adapter ((frame run hz (i := 218) (by unfold Kept; decide)).trans h.dest)
    ((frame run hz (i := 219) (by unfold Kept; decide)).trans h.count) bounded ready.live site
  have low (i : ℕ) (lo : 210 ≤ i) (hi : i ≤ 214) : u.mem i = s.mem i :=
    (mv.frame _ (by simp [touched]; omega)).trans (frame run hz (by unfold Kept; omega))
  have high (i : ℕ) (lo : 258 ≤ i) : u.mem i = z.state.mem i :=
    mv.frame _ (by simp [touched]; omega)
  have Xh := l.xHigh
  have qh := l.vHigh
  have ah := l.zHigh
  have mx := h.mx
  have qt := h.endZero
  refine ⟨u,mv,⟨⟨(low _ (by decide) (by decide)).trans h.args.rows,
    (low _ (by decide) (by decide)).trans h.args.cols,
    (low _ (by decide) (by decide)).trans h.args.matrix,
    (low _ (by decide) (by decide)).trans h.args.target,
    (low _ (by decide) (by decide)).trans h.args.coeff⟩,dst,by rw [ct,len],?_,?_,?_⟩⟩
  · intro i j
    have bound := Edge.flat_bound i j
    exact (high _ (by omega)).trans ((previous _ (by omega) (by omega)).trans (h.matrix i j))
  · intro i
    exact (high _ (by omega)).trans ((previous _ (by omega) (by omega)).trans (h.target i))
  · intro i j
    exact (high _ (by omega)).trans (stored i j)

structure Selected (x q a buf w : ℕ) (Q : Basis m n) (X : IntTable m n)
    (e : ℚ) (pos : 0 < n) (z : Exit (Tape n)) (t : State) : Prop where
  next : t.pc = z.state.pc + 90
  alive : t.halted = false
  result : ShortestRAM.Result x q a buf (width w (svpBits Q).length) Q X e pos z.value t.mem

theorem select (run : Execution H S f p out d (a+n*n) T k s Q μ)
    (h : Inputs x q a buf f p w k X Q s) (hz : z ∈ μ.support)
    (full : LinearIndependent ℚ Q.col) (clear : Cleared Q X e) (pos : 0 < n)
    (site : Guest.Placed H z.state.pc (code z.state.pc)) :
    ∃ t fee, Adaptive.Move H (edits a buf n k) (cap f z.state.pc w m n k (svpBits Q).length)
        z.state t fee ∧ Selected x q a buf w Q X e pos z t := by
  unfold code at site
  obtain ⟨u,mv,input⟩ := handoff run h hz (Compile.placed_left site)
  have pl := Compile.placed_right site
  rw [transfer_length,← mv.next] at pl
  have ok : z.value ∈ (SVPBoost.tapes S Q T k).support := by
    rw [← run.law]
    exact (PMF.mem_support_map_iff ..).mpr ⟨_,hz,rfl⟩
  have len := (SVPBoost.tapes_support _).mp ok |>.1
  have bufOK : Buffers (arena f w m n (svpBits Q).length) x q a buf m n z.value.length := by
    rw [len]; exact h.lay
  obtain ⟨t,pc,live,result,span,time,pre,_⟩ :=
    ShortestRAM.placed pos clear full input bufOK (fits input pos h.small ok)
      (ScoreRAM.window_fits ..) mv.live pl (show u.pc+87 ≤ z.state.pc+90 by rw [mv.next])
  rw [len] at span time pre
  have path : Clear.Path H u t (ShortestRAM.ticks m n k) (t.time-u.time)
      (ShortestRAM.writes a buf n k) := by
    have ht : t.time ≥ u.time := (FasterSVP.RAM.run_mono H (ShortestRAM.ticks m n k) u t
      (show t ∈ (LinftySVP.Algorithm.run H (ShortestRAM.ticks m n k) u).support by rw [span.run]; simp)).1
    exact ⟨span.run,live,(Nat.add_sub_of_le ht).symm,pre⟩
  let fee : Adaptive.Charge := ⟨3 + ShortestRAM.ticks m n k,
    Clear.blockCharge copyOps z.state.mem + (t.time-u.time)⟩
  refine ⟨t,fee,⟨(mv.move.path.enlarge Finset.subset_union_left).join
    (path.enlarge Finset.subset_union_right),le_rfl,Nat.add_le_add mv.move.bound.2 ?_⟩,
    by rw [pc,mv.next],live,result⟩
  exact Nat.sub_le_iff_le_add'.mpr time

#print axioms code
#print axioms handoff
#print axioms select
end CVPRelease.BatchPick
