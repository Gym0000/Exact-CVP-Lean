import ExactCVP.ReleasePeelRAMCode

/-! # Paid header updates and preservation of resident arrays -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.PeelRAM
open LayerInit (Source Valid nextSource)

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open Edge (ExactRun)
open RouteKeysRAM (addressWidth)

def advanceRegs : Finset ℕ := {20,102,103,104,106,113}

variable {a b : Source} {m v : Mem} {B k : ℕ} {W : Window}

theorem mem_advance {q : ℕ} :
    q ∈ advanceRegs ↔ q = 20 ∨ q = 102 ∨ q = 103 ∨ q = 104 ∨ q = 106 ∨ q = 113 := by
  simp only [advanceRegs,Finset.mem_insert,Finset.mem_singleton]

theorem Entry.keep (e : Entry a B m) (f : LayerInit.Preserved a m v) : Entry a B v :=
  ⟨f.input e.input,(f 116 (.inr (.inr (.inr (.inl (by decide)))))).trans e.total⟩

theorem Entry.ctrl (e : Entry a B m) (h : Valid a) : Entry a B (m.update ctl 1) := by
  apply e.keep
  intro q hq
  have ne : q ≠ 256 := by
    rcases hq with bank | ptr | groups | saved | src
    all_goals try omega
    exact (h.source src).1.ne'
  simp [show ctl = 256 from rfl,ne]

theorem resident_transfer (res : LayerJoin.Resident b.table m)
    (same : ∀ q ∈ RouteKeysRAM.sources b.table, v q = m q) : LayerJoin.Resident b.table v := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    exact (same _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Edge.row_mem b.src i j)))).trans (res.coeff i j)
  · intro i j
    exact (same _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Edge.row_mem b.mat i j)))).trans (res.matrix i j)
  · intro i
    exact (same _ (Finset.mem_union_right _ (RouteKeysRAM.mem_column _ i))).trans
      (res.paths i)

theorem resident_keep (hb : Valid b) (res : LayerJoin.Resident b.table m)
    (high : ∀ q, 256 < q → v q = m q) : LayerJoin.Resident b.table v :=
  resident_transfer res (fun q mem => high q (hb.source mem).1)

/-- The seven instructions use the published registers even in the empty case.
Only the level needs a word bound independent of the heap endpoint. -/
theorem advance_exact (e : Entry a B m) (level : a.j = k+1)
    (hb : Valid (nextSource a)) (res : LayerJoin.Resident (nextSource a).table m)
    (x : m 110 = ((nextSource a).src : ℤ)) (r : m 111 = ((nextSource a).paths : ℤ))
    (ptr : m 115 = ((nextSource a).p : ℤ)) (len : m 212 = ((nextSource a).u : ℤ))
    (limit : (nextSource a).p ≤ W.hi) (wide : a.j.size ≤ (W.env 0).width) :
    ∃ v, ExactRun W (block advanceOps) m v 7 advanceRegs ∧ Entry (nextSource a) B v := by
  have room := hb.high.trans_le limit
  have wx := addressWidth (W := W) ((Nat.le_add_right ..).trans (hb.srcEnd.trans limit))
  have wr := addressWidth (W := W) ((Nat.le_add_right ..).trans (hb.pathsEnd.trans limit))
  have wu := addressWidth (W := W) ((Nat.le_add_left ..).trans (hb.pathsEnd.trans limit))
  have wj : addrBits a.j ≤ (W.env 0).width := wide
  have zero : mag 0 ≤ (W.env 0).width := Nat.zero_le _
  have one : mag 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W advanceOps m := by
    simp [advanceOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,x,r,ptr,len,e.input.level,wx,wr,wu,wj,zero,one,addressWidth limit]
    omega
  have write : writesIn advanceRegs advanceOps m := by
    simp [advanceOps,writesIn,Named.Op.lower,writeAddress,advanceRegs]
  have path := ExactRun.ofBlock advanceOps safe write
  have same (q : ℕ) (hq : q ∉ advanceRegs) := path.frame q hq
  refine ⟨_,path,⟨⟨(same 100 (by decide)).trans e.input.dim,
    (same 101 (by decide)).trans e.input.cols,?_,?_,?_,(same 105 (by decide)).trans e.input.mat,
    ?_,?_,(same 114 (by decide)).trans e.input.groups,
    resident_keep hb res (fun q hq => same q (by rw [mem_advance]; omega))⟩,
    (same 116 (by decide)).trans e.total⟩⟩
  all_goals simp [advanceOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,x,r,ptr,len,
    e.input.level,next_level,level]

theorem quota_exact (h : Valid a) (e : Entry a B m) (room : 256 < W.hi) (cap : B ≤ W.hi) :
    ∃ v, ExactRun W (block quotaOps) m v 2 {204} ∧ Entry a B v ∧ v 204 = (B : ℤ) := by
  have zero : mag 0 ≤ (W.env 0).width := Nat.zero_le _
  have safe : safeBlock W quotaOps m := by
    simp [quotaOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,e.total,zero,addressWidth cap]
    omega
  have write : writesIn {204} quotaOps m := by
    simp [quotaOps,writesIn,Named.Op.lower,writeAddress]
  have path := ExactRun.ofBlock quotaOps safe write
  refine ⟨_,path,e.keep ?_,?_⟩
  · intro q hq
    apply path.frame
    rw [Finset.mem_singleton]
    rcases hq with bank | ptr | groups | saved | src
    all_goals try omega
    have := (h.source src).1
    omega
  · simp [quotaOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,e.total]

/-- The next entry uses the exact post-emission memory and retains the original N and B. -/
theorem reuse {P : Image} {s w z : CPU} {t : ℕ}
    (h : Valid a) (high : 257 < a.p) (e : Entry a B s.mem) (level : a.j = k+1)
    (call : LayerInit.MiddleLinked P s a w z t)
    (limit : (nextSource a).p ≤ W.hi) (wide : a.j.size ≤ (W.env 0).width) :
    ∃ v, ExactRun W (block advanceOps) z.mem v 7 advanceRegs ∧
      Entry (nextSource a) B v ∧ Valid (nextSource a) ∧ 257 < (nextSource a).p ∧
      2*(nextSource a).u ≤ a.u ∧ (nextSource a).table.coeffBits ≤ a.table.coeffBits ∧
      (nextSource a).table.pathBits ≤ a.table.pathBits := by
  obtain ⟨hb,_,res,_,_,_,x,r,ptr,len,shrink⟩ :=
    LayerInit.middle_reuse h (LayerInit.middle_high high) call
  have keep := LayerInit.keep_both h (LayerInit.middle_space h (LayerInit.middle_high high)).free
    call.returned.frame
  obtain ⟨v,path,ready⟩ := advance_exact (e.keep keep) level hb res x r ptr len limit wide
  exact ⟨v,path,ready,hb,by rw [next_ptr]; omega,shrink⟩

#print axioms advanceOps
#print axioms quotaOps
#print axioms advance_exact
#print axioms quota_exact
#print axioms reuse

end CVPRelease.PeelRAM
