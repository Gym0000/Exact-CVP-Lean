import ExactCVP.ReleaseHeadRateUniform

/-! # The polynomial on a placed physical execution

We keep the stopped law, the actual clock and write traces and the
library run at the handoff. In cached mode the intermediate scan reads
the just-drawn shear and writes the rational rows into the free bank.
No initial contents of that bank are used as premises.
-/

namespace CVPRelease.HeadRate

open EndLeaf (Request)
open TreeHead (Args keyed Entry Delivery Joint)
open ForestLoop (Batch)
open FreshForest (job tables offset prepareTime pre Out)
open CVP.BinaryFiber (Maps)
open LinftySVP.Algorithm (Memory State Program run)
open RSA.RAM.Lib (WordsAt PrefixIn)
open LinftySVP.Algorithm.Structured (SameOutside)
open RSA.RAM.Lib.Compose (Runs)
open CVPRelease.Flow (Exit)

variable {D c b U fuel price : ℕ} {a : Args} {t : Batch} {q : Request t.d t.r D c}
  {mode : Bool} {s z : State} {P : Program} {E : Finset ℕ}
  {M : Maps (15*t.d) t.r} {μ : PMF (Exit (Maps (15*t.d) t.r))}

def Source (mode : Bool) (t : Batch) (a : Args) (q : Request t.d t.r D c) (m : Memory) :=
  if mode then TreeHead.Cached.Chart a q m else
    a.rows + c*(2+2*t.n) ≤ a.p ∧ WordsAt m a.rows q.base.leaf.problem.rows ∧
    (c = 0 ∨ t.d = 0 ∨ t.r = 0)

/-- Evidence for the mode-specific part of this same stopped path. -/
def Arm (mode : Bool) (t : Batch) (a : Args) (q : Request t.d t.r D c)
    (P : Program) (s : State) (M : Maps (15*t.d) t.r) (z : State) : Prop :=
  if mode then
    ∃ (w y : State) (j : ℕ), w.pc = s.pc+142 ∧
      TreeHead.Cached.Prepared a q M s.mem w.mem ∧
      TreeHead.Cached.Scan a q M w y j ∧
      PrefixIn ShearRAM.batchText w.mem j (TreeHead.Cached.rowWrites a t.d t.r c) ∧
      Runs (TreeHead.Cached.window a q) ShearRAM.batchText w.mem
        (TreeHead.Cached.rowCost a q) (TreeHead.Cached.rowWrites a t.d t.r c)
        (fun u => u = y.mem ∧ WordsAt u (a.draw t.d t.r).next
          (LevelReuse.rows (TreeHead.Cached.cache q) M q.J q.hk)) ∧
      LeafPorts.Execution (keyed q M) (TreeHead.Cached.bases a t.d t.r c) a.k P y z
  else PrefixIn TreeHead.text s.mem (TreeHead.ticks a q) (TreeHead.writes (a.draw t.d t.r))

/-- The uniform cap also applies to the actual time and fuel in the
coupling. Delivery.prepared contains the 35-instruction Runs judgment. -/
structure Placed (mode : Bool) (t : Batch) (a : Args) (q : Request t.d t.r D c)
    (P : Program) (s : State) (U fuel price : ℕ) (E : Finset ℕ)
    (μ : PMF (Exit (Maps (15*t.d) t.r))) : Prop where
  bound : Uniform t a q s.pc mode U
  charge : fuel+price = prepareTime (t := t) mode a q s.pc
  joint : Joint a q (tables mode t a c) (s.pc+offset mode) fuel price E P s μ
  stage : FlagImage.Stage P s U (CVP.Poisson.uniform (Maps (15*t.d) t.r))
    (Out mode t a q s) μ
  touched : ∀ i, 256 < i → (i ∈ E ↔ a.p ≤ i ∧ i < (tables mode t a c).free)
  arm : ∀ x ∈ μ.support, Arm mode t a q P s x.value x.state

theorem Placed.all (h : Placed mode t a q P s U fuel price E μ) (M : Maps (15*t.d) t.r) :
    let J := job mode t a q s.pc M
    ∃ z j, Exit.mk M z j ∈ μ.support ∧ z ∈ (run P j s).support ∧
      j ≤ U ∧ z.time ≤ s.time + U ∧ z.pc = J.pc ∧ z.halted = false ∧
      J.Input z.mem ∧ J.Valid ∧ Limits t a J U ∧
      SameOutside E s.mem z.mem ∧ TreeHead.PaidPath P s z j (15*t.d*t.r) price E ∧
      Arm mode t a q P s M z := by
  intro J
  obtain ⟨z,j,hz,hj,path,del,paid⟩ := h.joint.possible M
  have cap := h.charge.trans_le h.bound.time
  exact ⟨z,j,hz,path,hj.trans ((Nat.le_add_right ..).trans cap),
    (h.stage.post _ hz).2,del.pc,del.live,del.input,del.valid,h.bound.keys M,
    del.frame,paid,h.arm _ hz⟩

theorem Placed.ports (h : Placed mode t a q P s U fuel price E μ)
    (x : Exit (Maps (15*t.d) t.r)) (hx : x ∈ μ.support) :
    let B := tables mode t a c
    let J := job mode t a q s.pc x.value
    ∃ y : State, y.pc = s.pc + offset mode ∧
      PrefixIn LeafPorts.text y.mem (LeafPorts.ticks (LeafPorts.mass q)) LeafPorts.writes ∧
      SameOutside LeafPorts.writes y.mem x.state.mem ∧
      Runs ((LeafPorts.params (keyed q x.value) B a.k).W (LeafPorts.mass q))
        LeafPorts.text y.mem (LeafPorts.ticks (LeafPorts.mass q)) LeafPorts.writes
        (fun u => u = x.state.mem ∧ J.Input u) := by
  intro B J
  obtain ⟨y,pc,e,run⟩ := (h.joint.support x hx).1.prepared
  obtain ⟨u,j,path,le,post,frame,written⟩ := run
  exact ⟨y,pc,e.call.paid.written,e.call.paid.frame,u,j,path,le,⟨post.1,post.2.2.2⟩,
    frame,written⟩

theorem of_joint (hi : 265 ≤ a.p) (u : Uniform t a q s.pc mode U)
    (eq : fuel+price = prepareTime (t := t) mode a q s.pc)
    (j : Joint a q (tables mode t a c) (s.pc+offset mode) fuel price E P s μ)
    (high : ∀ i, 256 < i → (i ∈ E ↔ a.p ≤ i ∧ i < (tables mode t a c).free))
    (low : ∀ i, 140 ≤ i → i < 160 → i ∉ E)
    (arm : ∀ x ∈ μ.support, Arm mode t a q P s x.value x.state) :
    Placed mode t a q P s U fuel price E μ := by
  have cap := eq.trans_le u.time
  refine ⟨u,eq,j,⟨j.stage.segment.weaken cap,j.stage.law,?_⟩,high,arm⟩
  intro x hx
  obtain ⟨d,time⟩ := j.stage.post x hx
  refine ⟨⟨d.toKept,d.pc.trans (Nat.add_assoc ..),d.live,d.valid,d.input,
    fun i l r => d.frame i (low i l r),?_⟩,time.trans (Nat.add_le_add_left cap _)⟩
  intro i top
  have grow : a.p ≤ (tables mode t a c).free := by rw [free_eq]; exact Nat.le_add_right ..
  exact d.frame i (by rw [high i (by omega)]; omega)

/-- A live placement at an arbitrary PC. No bounds on the length or
behavior of the continuation or on prior time and peak are needed. -/
theorem placed (e : Entry a q s.mem) (src : Source mode t a q s.mem)
    (live : s.halted = false) (site : Guest.Placed P s.pc (pre mode s.pc))
    (u : Uniform t a q s.pc mode U) :
    ∃ fuel price E μ, Placed mode t a q P s U fuel price E μ := by
  have high : 265 ≤ (a.draw t.d t.r).p := e.fit.high
  have grow := e.fit.high.trans (TreeHead.Cached.grow a t.d t.r)
  cases mode
  · simp only [Source,Bool.false_eq_true,ite_false] at src
    obtain ⟨ret,j,_,stores,_⟩ := TreeHead.release e src.1 src.2.1 src.2.2 live site
    refine ⟨_,_,_,_,of_joint e.fit.high u rfl j
      (fun _ hi => TreeHead.high_writes hi) ?_ (fun _ _ => stores)⟩
    intro i l r
    simp only [TreeHead.writes,Finset.mem_union,TreeHead.mem_save,MatrixDraw.mem_writes,
      TreeHead.mem_wire,LeafPorts.mem_writes]
    omega
  · simp only [Source,ite_true] at src
    obtain ⟨v,out,mid,ws,ys,ret,lens,h,stage,_⟩ := TreeHead.Cached.spec e src live site
    have j := Joint.of_stage h.segment stage (by
      intro x hx
      obtain ⟨M,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
      exact h.trace M)
    refine ⟨_,_,_,_,of_joint e.fit.high u rfl j
      (fun _ hi => TreeHead.Cached.high_writes hi) ?_ ?_⟩
    · intro i l r
      simp only [TreeHead.Cached.writes,TreeHead.Cached.restWrites,Finset.mem_union,
        TreeHead.mem_save,MatrixDraw.mem_writes,TreeHead.mem_wire,LeafPorts.mem_writes,
        TreeHead.Cached.mem_setup,TreeHead.Cached.rowWrites,ShearRAM.batchWrites,
        ShearRAM.mem_footprint]
      omega
    · intro x hx
      obtain ⟨M,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
      simp only [Arm,ite_true]
      exact ⟨ws M,ys M,lens M,by rw [(h.setup M).next,h.pcWire],h.prepared M,
        h.scan M,(h.scan M).written,TreeHead.Cached.scan_runs (h.scan M),h.leaf M⟩

#print axioms Placed.all
#print axioms Placed.ports
#print axioms of_joint
#print axioms placed

end CVPRelease.HeadRate
