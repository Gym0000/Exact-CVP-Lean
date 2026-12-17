import ExactCVP.ReleaseRouteBatchFrame

/-! # The five-instruction adapter and the zero-mark decoder -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.RouteBatch
open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.PairStream
open Edge (ExactRun)

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {a : Batch} {m : Mem} {t : a.Tape} {P : Image} {s z : CPU}

theorem link_exact (h : Valid a) (r : Ready a m) (stop : m 208 = (a.paths : ℤ))
    (tags : TapeRAM.Resident m a.p t) :
    ∃ v, ExactRun a.window (block linkOps) m v 5 linkRegs ∧ Linked a t v := by
  have hi := h.room
  have wu := RouteKeysRAM.addressWidth a.bounds.2.2.2.1
  have wp := RouteKeysRAM.addressWidth a.bounds.2.2.2.2.2
  have wz : mag 0 ≤ (a.window.env 0).width := Nat.zero_le _
  have endPt : a.marks ≤ a.window.hi := (Nat.le_add_right _ _).trans a.free_le
  have wm : mag ((a.paths : ℤ)+a.u) ≤ (a.window.env 0).width := by
    simpa only [Batch.marks, Nat.cast_add] using address_word endPt
  have ok : safeBlock a.window linkOps m := by
    simp [linkOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, stop, r.count, wu, wp, wz, wm]
    omega
  have wr : writesIn linkRegs linkOps m := by
    simp [linkOps, writesIn, Named.Op.lower, writeAddress, linkRegs]
  have path := ExactRun.ofBlock linkOps ok wr
  refine ⟨_,path,⟨⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩⟩
  case refine_8 =>
    intro i
    have := h.high
    exact (path.frame _ (by simp only [linkRegs, Finset.mem_insert, Finset.mem_singleton]
                            omega)).trans (tags i)
  all_goals simp [linkOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, stop,
    r.groups, r.args.base, r.width, r.depth, r.count, Batch.free, Batch.marks]

/-- The memory interface for the entire deterministic suffix. -/
theorem decode_runs (h : Valid a) (r : Ready a m) (stop : m 208 = (a.paths : ℤ))
    (tags : TapeRAM.Resident m a.p t) :
    Runs a.window decode m (decodeTicks a) (decodeWrites a) (Decoded a t) := by
  obtain ⟨v,path,linked⟩ := link_exact h r stop tags
  refine (path.runs (post := Linked a t) linked).seq ?_
  intro u _ l
  have cert := RouteTape.decode_list h.layout l.args l.tape
  apply cert.runs.result
  exact fun _ fr post => l.finish h fr post.1 post.2.1 (post.2.2 (fun _ => ()))

/-- The exact path and the charged physical span end in the same memory.
This identifies the output of the library call with the one at the
caller's actual PC, including the initial dirty scratch words. -/
structure Suffix (P : Image) (a : Batch) (t : a.Tape) (s z : CPU) : Prop where
  path : ExactRun a.window decode s.mem z.mem (decodeTicks a) (decodeWrites a)
  span : Span a.window P.length P s z (decodeTicks a)
  pc : z.pc = s.pc + 52
  live : z.halted = false
  out : Decoded a t z.mem

theorem decode_placed (h : Valid a) (r : Ready a s.mem)
    (stop : s.mem 208 = (a.paths : ℤ)) (tags : TapeRAM.Resident s.mem a.p t)
    (live : s.halted = false) (installed : At P s.pc (TapeRAM.image decode s.pc)) :
    ∃ z, Suffix P a t s z := by
  obtain ⟨v,first,l⟩ := link_exact h r stop tags
  obtain ⟨w,mem,pc,ok,spans⟩ := first.steps s rfl
  subst v
  have start : At P s.pc (TapeRAM.image (block linkOps) s.pc) := installed.first
  have span := spans P live start P.length (Pilot.B.drawPlacement_end start (by decide))
  have site : At P w.pc (TapeRAM.image RouteTape.listText w.pc) := pc ▸ installed.second
  have cert := RouteTape.decode_list h.layout l.args l.tape
  obtain ⟨z,_,ret,post,_⟩ := cert.placed P w rfl (ok live) site
  have result := l.finish h ret.frame post.1 post.2.1 (post.2.2 (fun _ => ()))
  obtain ⟨u,checked,_⟩ := RouteTape.list_exact (fun _ : Front.Bits 0 => ()) h.layout
    RouteTape.list_room l.args (RouteTape.tagged_on l.tape)
  obtain ⟨y,other,eq⟩ := checked.placed (ok live) site (by decide)
  have same := ret.unique other
  subst y
  subst u
  refine ⟨z,⟨(first.enlarge Finset.subset_union_left).seq
    (checked.toExactRun.enlarge Finset.subset_union_right),span.join ret.span,?_,ret.live,result⟩⟩
  rw [ret.pc,pc]
  rfl

#print axioms decodeTicks
#print axioms link_exact
#print axioms decode_runs
#print axioms decode_placed

end CVPRelease.RouteBatch
