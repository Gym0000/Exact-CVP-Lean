import ExactCVP.ReleaseTreeEdgeCode

/-! # The deterministic transfer at the actual producer return -/

namespace CVPRelease.TreeEdge

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPRelease.Flow (Segment Exit)
open LeafBatch (Job Row Route)
open FlagImage (Stage)
open CVP.IntegerAveraging (Vec)

variable {d r D c : ℕ} {J : Job d r D c} {P : Program} {s z : State}

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {a : Args} {xs : List (Row (15*d+r))} {m v : Memory}
variable {x : Exit (List (Row (15*d+r)))} {μ : PMF (Exit (List (Row (15*d+r))))}

/-- The window depends only on widths of values read by the adapter. -/
def win (J : Job d r D c) (a : Args) : Window :=
  ⟨258,256+d+r+J.k+J.dst+J.stop+a.j+a.mat+a.B+a.prior+a.acc+a.remaining,0,by decide⟩

def linkTime (J : Job d r D c) (a : Args) :=
  let A := ScalarBounds.bits (max (win J a).hi (J.pc+576))
  (1 + 3*A + Nat.pow (0+A+2+1) 2)*11

structure Transfer (J : Job d r D c) (a : Args) (m : Memory) : Prop where
  bank : Bank J a m
  zero : m 101 = 0
  count : m 100 = J.k
  base : m 102 = J.dst
  stop : m 219 = J.stop

theorem adapter_safe (h : Transfer J a m) : safeBlock (win J a) ops m := by
  have room : 256 ≤ (win J a).hi := by unfold win; simp only; omega
  have fit (i : ℕ) (hi : i ≤ (win J a).hi) :
      addressBits i ≤ ((win J a).env 0).width := address_word hi
  have hd := fit d (by simp only [win]; omega)
  have hr := fit r (by simp only [win]; omega)
  have hk := fit J.k (by simp only [win]; omega)
  have hb := fit J.dst (by simp only [win]; omega)
  have hs := fit J.stop (by simp only [win]; omega)
  have hj := fit a.j (by simp only [win]; omega)
  have hm := fit a.mat (by simp only [win]; omega)
  have hB := fit a.B (by simp only [win]; omega)
  have hp := fit a.prior (by simp only [win]; omega)
  have ha := fit a.acc (by simp only [win]; omega)
  have hn := fit a.remaining (by simp only [win]; omega)
  obtain ⟨⟨dim,cols,level,mat,cap,prior,acc,rem⟩,zero,count,base,stop⟩ := h
  simp [ops,safeBlock,safeOp,Named.Op.lower,instruction,eval,memoryAddresses,operands,
    Finsupp.update_apply,dim,cols,level,mat,cap,prior,acc,rem,zero,count,base,stop]
  omega

/-- No word above the bank is touched, including the freshly written rows. -/
theorem adapter_exact (g : Layout J a) (b : J.Layout) (h : Transfer J a m)
    (raw : Raw J a m) (len : xs.length = J.k) (words : WordsAt m J.dst (cw xs)) :
    ∃ v, Edge.ExactRun (win J a) adapter m v 11 regs ∧
      RouteBatch.Input (batch J a xs) v ∧ AppendRegs a v := by
  have wr : writesIn regs ops m := by simp [ops,writesIn,Named.Op.lower,writeAddress,mem_regs]
  have path := Edge.ExactRun.ofBlock ops (adapter_safe h) wr
  have same (i : ℕ) (hi : 256 < i) : evalBlock ops m i = m i :=
    path.frame i (by rw [mem_regs]; omega)
  have matrix := raw.keep g (v := evalBlock ops m) (fun i hi _ => same i hi)
  have data : WordsAt (evalBlock ops m) J.dst (cw xs) :=
    fun i => (same _ (b.high.trans_le (Nat.le_add_right ..))).trans (words i)
  obtain ⟨⟨dim,cols,level,mat,cap,prior,acc,rem⟩,zero,count,base,stop⟩ := h
  refine ⟨_,path,⟨?_,?_,?_,?_,?_,?_,?_,?_,(PeelRAM.words_iff ..).mp data,matrix⟩,?_,?_,?_,?_⟩
  all_goals simp [batch,ops,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,
    dim,cols,level,mat,cap,prior,acc,rem,zero,count,base,stop,len]

/-- The placed link identifies both endpoints and charges the 11 actual instructions. -/
structure Link (J : Job d r D c) (a : Args) (P : Program)
    (x : Exit (List (Row (15*d+r)))) (z : State) : Prop where
  paid : PickRow.Charged (win J a) P adapter x.state z 11 11 (linkTime J a) regs
  pc : z.pc = J.pc+576
  valid : RouteBatch.Valid (batch J a x.value)
  input : RouteBatch.Input (batch J a x.value) z.mem
  append : AppendRegs a z.mem

theorem Link.runs (l : Link J a P x z) :
    Runs (win J a) adapter x.state.mem 11 regs (fun v =>
      v = z.mem ∧ RouteBatch.Input (batch J a x.value) v ∧ AppendRegs a v) ∧
    PrefixIn adapter x.state.mem 11 regs ∧ SameOutside regs x.state.mem z.mem :=
  ⟨l.paid.toReturn.runs le_rfl ⟨rfl,l.input,l.append⟩,l.paid.written,l.paid.frame⟩

theorem link_history (b : J.Layout) (g : Layout J a) (input : Input J a s.mem)
    (hist : LeafBatch.History J P s x)
    (code : At P (J.pc+565) (TapeRAM.image adapter (J.pc+565))) :
    ∃ z, Link J a P x z := by
  have res := hist.result b
  have fr := route_frame (producer_route b hist)
  have raw := input.raw.keep g (v := x.state.mem) (fun i hi lo => fr i (mark_away b hi lo))
  have h : Transfer J a x.state.mem :=
    ⟨bank_after b input.bank hist,res.ready.saved.left,res.ready.saved.count,
      res.ready.saved.base,res.ready.input.destPtr⟩
  obtain ⟨v,path,ready,app⟩ := adapter_exact g b h raw res.length res.data.words_zero
  obtain ⟨z,mem,ret⟩ := PickRow.returning res.live path.steps path.frame path.writes
  subst v
  have rate : (win J a).unit (x.state.pc + (lowered adapter).size)*11 ≤ linkTime J a := by
    rw [adapter_size,res.pc,linkTime,ScalarBounds.bits_eq_size]
    exact le_rfl
  rw [← res.pc] at code
  exact ⟨z,ret.charge rfl le_rfl rate code,by rw [ret.pc,adapter_size,res.pc],
    valid b g res.length,ready,app⟩

theorem link (b : J.Layout) (g : Layout J a) (input : Input J a s.mem)
    (e : LeafBatch.Batch J P s μ) (hx : x ∈ μ.support)
    (code : At P (J.pc+565) (TapeRAM.image adapter (J.pc+565))) :
    ∃ z, Link J a P x z := link_history b g input (e.path x hx) code

#print axioms win
#print axioms linkTime
#print axioms adapter_safe
#print axioms adapter_exact
#print axioms Link.runs
#print axioms link

end CVPRelease.TreeEdge
