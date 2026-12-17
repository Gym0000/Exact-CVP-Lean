import ExactCVP.ReleaseEmptyTreeForest

/-! # Consumers at the three breakpoints -/

namespace CVPRelease.EmptyTree
open LinftySVP.Algorithm (Memory Program State run run_add bits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP CVP.BinaryFiber CVP.IntegerAveraging
open FlagImage (Stage Local)
open CVPRelease.Flow (Exit Segment)
open Guest (Clean)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

variable {a : Args} {xs : List (Vec a.n)} {P : Program} {s : State}
  {v : a.Matrix → State} {out final copied ret : a.Label → State} {delay : a.Label → ℕ}
  {x : a.Label} {y : State}

/-- The route law conditioned on the matrix, including all three
observations of the final memory of the online call. -/
theorem Execution.conditional (r : Execution P s a v out final delay) (M : a.Matrix) :
    let b := a.batch M
    let μ := RouteBatch.onlineExits b (fun t => final (M,t)) (fun t => delay (M,t))
    Segment P (v M) b.onlineTicks μ ∧
    μ.map (fun y => decode a y.state.mem) = (Poisson.uniform a.Tape).map (Prod.mk M) ∧
    μ.map (fun y => observe a y.state.mem) =
      (SplitPaths.routeWords a.j a.u).map (fun rs => (M,rs,a.gather M rs)) ∧
    μ.map (fun y => PeelRAM.readback a.n y.state.mem) = TreeLaw.law b ∧
    ∀ y ∈ μ.support, PeelRAM.Output (a.source (M,y.value)) a.B y.state.mem ∧
      Data a (M,y.value) y.state.mem := by
  intro b μ
  refine ⟨(r.online M).segment,?_,?_,?_,?_⟩
  · unfold μ
    rw [RouteBatch.onlineExits,PMF.map_comp]
    exact congrArg (Poisson.uniform a.Tape).map (funext fun t => (r.data (M,t)).label)
  · unfold μ
    rw [RouteBatch.onlineExits,PMF.map_comp,SplitPaths.routeWords,PMF.map_comp]
    exact congrArg (Poisson.uniform a.Tape).map (funext fun t => (r.data (M,t)).observed)
  · unfold μ
    rw [RouteBatch.onlineExits,PMF.map_comp,TreeLaw.law_eq]
    exact congrArg (Poisson.uniform a.Tape).map (funext fun t =>
      (r.data (M,t)).roots.trans (b.online_eq t))
  · intro y hy
    obtain ⟨t,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact ⟨(r.peeled (M,t)).output,r.data (M,t)⟩

/-- A root-list consumer can forget the random label. The witness for
the actual peel is recoverable from the memory at the breakpoint. -/
structure Roots (a : Args) (s : State) (ys : List (Vec a.n)) (z : State) : Prop where
  peeled : Peeled a s (decode a z.mem) z
  value : PeelRAM.readback a.n z.mem = ys
  count : z.mem 212 = ys.length
  debit : z.mem 204 = ((a.B-ys.length : ℕ) : ℤ)
  dense : Edge.TableAt z.mem (z.mem 110).toNat ys.get
  cap : ys.length ≤ a.B
  clean : Clean (z.mem 115).toNat z.mem
  semantic : ys = SplitPaths.collect (MatrixDraw.readWords a.d a.r z.mem) a.j a.B
    (ZeroMarks.zeros a.n a.u) (readPaths a z.mem)

theorem Peeled.roots (p : Peeled a s x y) : Roots a s (a.roots x) y := by
  refine ⟨by rw [p.data.label]; exact p,p.data.roots,p.data.count,p.data.debit,?_,
    a.cap x,?_,?_⟩
  · rw [p.data.dest,Int.toNat_natCast]
    exact (PeelRAM.words_iff ..).mp p.data.words
  · rw [p.data.free,Int.toNat_natCast]
    exact p.data.clean
  · have eq : MatrixDraw.readWords a.d a.r y.mem = x.1 := congrArg Prod.fst p.data.label
    rw [p.data.paths,eq]
    exact a.collect x

theorem Execution.consumer (r : Execution P s a v out final delay) :
    ∃ μ, Stage P s (a.treeCharge P.length s.pc) a.rootLaw (Roots a s) μ ∧
      μ.map (fun y => PeelRAM.readback a.n y.state.mem) = a.rootLaw := by
  refine ⟨_,⟨r.stage.segment.map a.roots,?_,?_⟩,?_⟩
  · rw [PMF.map_comp,← a.roots_law,← r.stage.law,PMF.map_comp]
    rfl
  · intro y hy
    obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact ⟨(r.stage.post w hw).1.roots,(r.stage.post w hw).2⟩
  · rw [PMF.map_comp]
    exact r.law.roots

/-- An end-to-end client observes the concatenation. -/
theorem Physical.collection (r : Physical P s a xs v out final copied ret delay) :
    ∃ μ, Stage P s (a.charge P.length s.pc) (a.rootLaw.map (xs ++ ·))
      (fun ys z => Returned a xs s (decode a z.mem) z ∧
        AppendRoots.readback a.n z.mem = ys ∧ z.mem 117 = ys.length ∧
        WordsAt z.mem a.base (cw ys)) μ := by
  refine ⟨_,r.stage.segment.map (fun x => xs++a.roots x),?_,?_⟩
  · rw [PMF.map_comp,← a.roots_law,← r.stage.law,PMF.map_comp,PMF.map_comp]
    rfl
  · intro y hy
    obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    obtain ⟨post,tm⟩ := r.stage.post w hw
    exact ⟨⟨post.data.label.symm ▸ post,post.controller.read,post.controller.stored,
      post.controller.words⟩,tm⟩

theorem Returned.kept (r : Returned a xs s x y) (hi : 265 ≤ a.p) :
    (∀ i, 140 ≤ i → i ≤ 159 → y.mem i = s.mem i) ∧
    (∀ i, 240 ≤ i → i < 256 → y.mem i = s.mem i) ∧
    (∀ i, 256 < i → i < a.p → (i < a.dst ∨ a.dst+a.words x ≤ i) → y.mem i = s.mem i) ∧
    (265 ≤ a.base → ∀ i, 256 < i → i < 265 → y.mem i = s.mem i) := by
  refine ⟨fun _ => r.bank hi,fun i l u => r.frame _ (writes_bank hi r.controller.high
    (protected_bank l u)),fun _ l u => r.high l (.inl u),?_⟩
  intro base i l u
  have b : a.base ≤ a.dst := Nat.le_add_right ..
  exact r.high l (.inl (by omega)) (.inl (by omega))

theorem Args.reserve_next (a : Args) (x : a.Label)
    (all : a.base+(a.old+a.left*a.B)*a.n ≤ a.p) (pos : 0 < a.left) :
    (a.advance x).base+((a.advance x).old+(a.advance x).left*(a.advance x).B)*
      (a.advance x).n ≤ (a.advance x).p := by
  change a.base+(a.old+(a.roots x).length+(a.left-1)*a.B)*a.n ≤ a.next x
  have eq : a.left*a.B = (a.left-1)*a.B+a.B := by
    rw [← Nat.succ_mul,show (a.left-1).succ = a.left by omega]
  have := a.cap x
  have le : a.old+(a.roots x).length+(a.left-1)*a.B ≤ a.old+a.left*a.B := by omega
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _).trans (all.trans (a.next_ge x))

#print axioms Execution.conditional
#print axioms Execution.consumer
#print axioms Physical.collection
#print axioms Returned.kept
end CVPRelease.EmptyTree
