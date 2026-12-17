import ExactCVP.ReleaseEndLeafImage

/-! # One physical execution through all four return addresses -/

namespace CVPRelease.EndLeaf

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber CVPBase RationalChart
open PickRow (Prepared Bases)

open LinftySVP.Algorithm (init run_add)
variable {d r D k H Y p dst : ℕ} {c : Prepared d r D k} {a : Bases}
    {m u : Memory} {W : Window}
variable {s y z u' v : State} {P : Program} {rev : ℕ}

/-- Only the reverse time is existential in this count. The first
summand uses the reader's actual rejection and binary search paths. -/
def fuel (c : Prepared d r D k) (rev : ℕ) :=
  c.leaf.batch.ticks + rev + (7 + MatVec.ticks (15*d+r) (15*d+r))

/-- y is the selected row handoff, z the reverse return, u the start of
MatVec and v the first state of the consumer. -/
structure Execution (P : Program) (s y z u v : State) (c : Prepared d r D k) (a : Bases)
    (p dst H Y rev : ℕ) : Prop where
  reader : PickRow.Execution P s y z c.leaf a H Y rev
  moves : PickRow.Return (window c a p dst H Y) adapter z u 7 regs
  args : MatVec.Args p a.vec dst (15*d+r) (15*d+r) 1 true u.mem
  operands : MatVec.Inputs p a.vec (operandBits c H Y) (Shear.T c.M c.J)
    c.leaf.problem.answer u.mem
  image : PickRow.Return (window c a p dst H Y) MatVec.imageText u v
    (MatVec.ticks (15*d+r) (15*d+r)) (MatVec.writes dst (15*d+r))
  adapted : run P 7 z = PMF.pure u
  multiplied : run P (MatVec.ticks (15*d+r) (15*d+r)) u = PMF.pure v
  log : Chunks.Follows P z (accesses c a p dst)
  result : Output c a p dst H Y v.mem
  paid : PickRow.Charged (window c a p dst H Y) P text s v (fuel c rev)
    (cap c a p dst s.pc H Y).ticks (cap c a p dst s.pc H Y).time (writes a dst (15*d+r) k)
  preserved : ∀ j ≤ fuel c rev, ∀ w ∈ (run P j s).support, Resident c a p dst w.mem ∧
    ∀ l, 256 < l → l ∉ rg a.vec (15*d+r) → l ∉ rg dst (15*d+r) → w.mem l = s.mem l

/-- Entry on the original reader descriptors and tagged tape. In particular
215, 216, 253 and the two writable vectors need no initialization. -/
theorem placed (b : Layout c a p dst) (hq : 0 < c.Q) (hn : 0 < c.nOrig)
    (hy : c.leaf.Small Y) (fields : PickRow.Chart c.leaf H)
    (h : Input c a p dst s.mem) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered text) s.pc)) :
    ∃ y z u v rev, Execution P s y z u v c a p dst H Y rev := by
  obtain ⟨y,z,rev,read,_,_,_,_,_,_,fr,limit,_⟩ :=
    PickRow.prepared_placed b.reader hq hn hy fields h.arrays h.tape live (P := P) code.first
  have saved := h.resident.frame b (fr.mono Finset.subset_union_left)
  obtain ⟨m,final,moves,args,ops,image,result,log⟩ := finish_exact b saved read.result
  obtain ⟨u,mem,f⟩ := PickRow.returning read.charged.live moves.steps moves.frame moves.writes
  subst m
  obtain ⟨v,mem,g⟩ := PickRow.returning f.live image.steps image.frame image.writes
  subst final
  have post : At P z.pc (fragment ctl (lowered finish) z.pc) := read.charged.pc ▸ code.second
  have mult : At P u.pc (fragment ctl (lowered MatVec.imageText) u.pc) := f.pc ▸ post.second
  obtain ⟨hi,wide⟩ := reader_window c a p dst H Y
  have all := (widen_return hi wide read.charged.toReturn).seq (f.seq g)
  have bound : fuel c rev ≤ (cap c a p dst s.pc H Y).ticks := by
    simp only [cap,steps,fuel,ScalarBounds.bits_eq_size]
    exact Nat.add_le_add_right limit _
  have pay := all.charge text_clean bound (price_le hq fields a p dst s.pc Y) code
  refine ⟨y,z,u,v,rev,read,f,args,ops,g,(f.placed P post.first _ le_rfl).run,
    (g.placed P mult _ le_rfl).run, log P z rfl f.start post, result, pay, ?_⟩
  intro j hj w hw
  have frame := pay.during hj hw
  exact ⟨h.resident.frame b frame, fun _ high t o => kept frame c.hk high t o⟩

theorem Execution.pcs (e : Execution P s y z u' v c a p dst H Y rev) :
    y.pc = s.pc+103 ∧ z.pc = s.pc+486 ∧ u'.pc = s.pc+493 ∧ v.pc = s.pc+524 ∧
      v.halted = false := by
  have hu := e.moves.pc
  rw [adapter_size,e.reader.pcs.2.1] at hu
  exact ⟨e.reader.pcs.1,e.reader.pcs.2.1,hu,e.paid.pc,e.paid.live⟩

theorem Execution.runs (e : Execution P s y z u' v c a p dst H Y rev) :
    Runs (window c a p dst H Y) text s.mem (cap c a p dst s.pc H Y).ticks
      (writes a dst (15*d+r) k) (Output c a p dst H Y) :=
  e.paid.toReturn.runs e.paid.count e.result

/-- The same returning fragment as a standalone library contract. -/
theorem runs (b : Layout c a p dst) (hq : 0 < c.Q) (hn : 0 < c.nOrig)
    (hy : c.leaf.Small Y) (fields : PickRow.Chart c.leaf H) (h : Input c a p dst m) :
    Runs (window c a p dst H Y) text m
      (steps (15*d+r) c.leaf.p (ScalarBounds.bits c.xs.length) H Y)
      (writes a dst (15*d+r) k) (Output c a p dst H Y) := by
  obtain ⟨_,_,_,_,_,e⟩ := placed (s := init m) b hq hn hy fields h rfl (At.self _)
  exact e.runs

/-- The exact meter of the next consumer starts at the actual return.
Its input vector is the complete signed read, even on exhaustion. -/
theorem Execution.resume (e : Execution P s y z u' v c a p dst H Y rev) (more : ℕ) :
    run P (fuel c rev+more) s = run P more v ∧
    v.mem 210 = ((15*d+r : ℕ) : ℤ) ∧ v.mem 214 = (dst : ℤ) ∧
    WordsAt v.mem dst (vw (marked c)) :=
  ⟨e.paid.resume more,e.result.args.rows,e.result.args.dest,e.result.words⟩

theorem move_of_charge {prog : Text} {E : Finset ℕ} {count : ℕ} {limit : Adaptive.Charge}
    (e : PickRow.Charged W P prog s v count limit.ticks limit.time E) :
    Adaptive.Move P E limit s v ⟨count,v.time-s.time⟩ := by
  have mem : v ∈ (run P count s).support := by rw [e.returned,PMF.mem_support_pure_iff]
  have mono := FasterSVP.RAM.run_time_mono _ _ _ _ mem
  exact ⟨⟨e.returned,e.live,(Nat.add_sub_of_le mono).symm,e.stores⟩,
    e.count,Nat.sub_le_iff_le_add'.mpr e.cost⟩

theorem Execution.move (e : Execution P s y z u' v c a p dst H Y rev) :
    Adaptive.Move P (writes a dst (15*d+r) k) (cap c a p dst s.pc H Y) s v
      ⟨fuel c rev,v.time-s.time⟩ := move_of_charge e.paid

#print axioms fuel
#print axioms placed
#print axioms Execution.pcs
#print axioms Execution.runs
#print axioms runs
#print axioms Execution.resume
#print axioms Execution.move

end CVPRelease.EndLeaf
