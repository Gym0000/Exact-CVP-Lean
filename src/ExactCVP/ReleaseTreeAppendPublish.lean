import ExactCVP.ReleaseTreeAppendCopy

/-! # Restoring the next iteration's arguments from live registers -/

namespace CVPRelease.TreeAppend

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open CVPRelease.Flow (Segment Exit)
open LeafBatch (Job Row Route)
open FlagImage (Stage)
open CVP.IntegerAveraging (Vec)
open TreeEdge (Args floorAddr)
open AppendRoots (cursor Controller)

variable {d r D c : ℕ} {J : Job d r D c} {a : Args} {P : Program} {s z : State}

open RouteKeysRAM.Table (bitCount bitCount_eq)

def publishWidth (J : Job d r D c) (a : Args) :=
  bitCount d + bitCount r + bitCount a.j + bitCount J.k + bitCount a.B +
    bitCount (TreeEdge.ceiling J a)

structure Sources (J : Job d r D c) (a : Args) (m : Memory) : Prop where
  dim : m 160 = d
  cols : m 161 = r
  level : m 162 = a.j
  arrivals : m 168 = J.k
  cap : m 164 = a.B
  ptr : m 115 = ((m 115).toNat : ℤ)
  bound : (m 115).toNat ≤ TreeEdge.ceiling J a

structure Next (J : Job d r D c) (a : Args) (m : Memory) : Prop where
  dim : m 100 = d
  cols : m 101 = r
  level : m 102 = a.j
  arrivals : m 103 = J.k
  cap : m 116 = a.B
  ptr : m 113 = m 115

structure Published (J : Job d r D c) (a : Args) (P : Program) (s z : State) : Prop where
  move : Move P publish (publishWidth J a) s z
  loaded : Transfers.loaded publish s.mem z.mem
  next : Next J a z.mem

variable {xs ys : List (Vec (15*d+r))} {left q : ℕ} {m : Memory} {v w : State}
    {y : Exit (TreeEdge.Sample (15*d+r))}

theorem Copy.free (e : Copy J a xs left ys P s z) : z.mem 115 = s.mem 115 :=
  AppendRoots.bank (e.incoming.high.trans_le (Nat.le_add_right ..)) e.appended.frame
    (by decide) (by decide) (by decide) (by decide)

theorem restore_sources (b : J.Layout) (start : Saved J a P s v)
    (p : TreeEdge.Branch (inner J) a P v y) (e : Copy J a xs left y.value.output P y.state w) :
    Sources J a w.mem := by
  have keep (i : ℕ) (lo : 120 ≤ i) (hi : i < 200) :=
    (e.bank lo hi).trans (edge_bank (inner_layout b) p lo hi)
  have o := p.output (inner_layout b)
  have bank := start.input.bank
  refine ⟨(keep _ (by decide) (by decide)).trans bank.dim,
    (keep _ (by decide) (by decide)).trans bank.cols,
    (keep _ (by decide) (by decide)).trans bank.level,
    (keep _ (by decide) (by decide)).trans start.arrivals,
    (keep _ (by decide) (by decide)).trans bank.quota,?_,?_⟩
  · rw [e.free,o.free,Int.toNat_natCast]
  · rw [e.free]
    exact o.last

theorem Sources.bounded (h : Sources J a m) :
    Transfers.bounded publish (publishWidth J a) m := by
  have free : bits (m 115) ≤ publishWidth J a := by
    conv_lhs => rw [h.ptr,Setup.bits_nat]
    rw [publishWidth,bitCount_eq (TreeEdge.ceiling J a)]
    exact (Nat.size_le_size h.bound).trans (Nat.le_add_left ..)
  have size (i : ℕ) : addressBits i = i.size := rfl
  simp [Transfers.bounded,publish,Transfers.src,Transfers.read,free,h.dim,h.cols,h.level,
    h.arrivals,h.cap,size]
  simp only [publishWidth,bitCount_eq]
  omega

theorem restore (h : Sources J a s.mem) (on : s.halted = false)
    (code : At P s.pc (Transfers.program publish s.pc)) :
    ∃ z, Published J a P s z := by
  have ok : Transfers.valid publish := by
    simp [Transfers.valid,publish,Transfers.dest,Transfers.src]
  obtain ⟨z,mv,_,out⟩ := Transfers.execute ok h.bounded on code
  refine ⟨z,mv,out,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · exact (out (r[100],r[160]) (by simp [publish])).trans h.dim
  · exact (out (r[101],r[161]) (by simp [publish])).trans h.cols
  · exact (out (r[102],r[162]) (by simp [publish])).trans h.level
  · exact (out (r[103],r[168]) (by simp [publish])).trans h.arrivals
  · exact (out (r[116],r[164]) (by simp [publish])).trans h.cap
  · exact (out (r[113],r[115]) (by simp [publish])).trans
      (mv.frame 115 (by rw [mem_publish]; decide)).symm

theorem Published.heap (h : Published J a P s z) (hi : 256 < q) : z.mem q = s.mem q :=
  h.move.frame _ (by rw [mem_publish]; omega)

theorem Published.free (h : Published J a P s z) : z.mem 115 = s.mem 115 :=
  h.move.frame _ (by rw [mem_publish]; decide)

theorem Published.controller (h : Published J a P s z) (e : Controller a.acc left xs s.mem) :
    Controller a.acc left xs z.mem :=
  e.keep (fun _ lo hi => h.move.frame _ (by rw [mem_publish]; omega))
    (fun _ lo _ => h.heap (e.high.trans_le lo))

/-- The suffix has a deterministic endpoint for the realized edge return. -/
structure Suffix (J : Job d r D c) (a : Args) (xs : List (Vec (15*d+r))) (left : ℕ)
    (ys : List (Vec (15*d+r))) (P : Program) (s z : State) : Prop where
  steps : ∃ w, Copy J a xs left ys P s w ∧ Published J a P w z

theorem Suffix.run_eq (h : Suffix J a xs left ys P s z) :
    run P (copyTicks (15*d+r) ys.length+7) s = PMF.pure z := by
  obtain ⟨w,copy,post⟩ := h.steps
  rw [run_add,copy.returned,PMF.pure_bind]
  exact post.move.run_eq

theorem Suffix.free (h : Suffix J a xs left ys P s z) : z.mem 115 = s.mem 115 := by
  obtain ⟨w,copy,post⟩ := h.steps
  exact post.free.trans copy.free

theorem finish (b : J.Layout) (g : TreeEdge.Layout J a) (res : Reserve J a xs left s.mem)
    (pc : s.pc = J.pc) (code : At P s.pc (image s.pc))
    (start : Saved J a P s v) (p : TreeEdge.Branch (inner J) a P v y) :
    ∃ z, Suffix J a xs left y.value.output P y.state z := by
  have mid : v.pc = (inner J).pc := start.move.next.trans (by rw [pc]; rfl)
  have ret := p.ret (inner_layout b) (inner_matrix g) start.input.raw mid
  have exitPC : y.state.pc = J.pc+1610 := ret.pc.trans (by rw [mid]; rfl)
  rw [pc] at code
  obtain ⟨_,_,collectSite,publishSite⟩ := sites code
  rw [← exitPC] at collectSite
  obtain ⟨w,e⟩ := collect (handoff b res start p) ret.last ret.append exitPC ret.live collectSite
  have last : w.pc = J.pc+1630 := e.pc.trans (by rw [exitPC])
  rw [← last] at publishSite
  obtain ⟨z,h⟩ := restore (restore_sources b start p e) e.live publishSite
  exact ⟨z,⟨w,e,h⟩⟩

#print axioms publishWidth
#print axioms restore_sources
#print axioms restore
#print axioms finish
end CVPRelease.TreeAppend
