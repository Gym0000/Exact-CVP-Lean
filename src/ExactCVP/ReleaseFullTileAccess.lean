import ExactCVP.ReleaseFullTilePad

/-! # Exact indirect addresses, signed payloads and ordering during padding

The trace is an observation in the caller's program. It is independent of
the incoming contents of the padding, the signed destination and scratch.
-/
namespace CVPRelease.FullTile

open CVP.BlockSearch
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt FitsTable RowAt)
open Split (IntTable)

open Edge (Log Observed loopLog loopLog_length)
open Chunks (blockLog indirect)

variable {a T d p q : ℕ} {W : Window} {m : Memory} {x : Fin d → ℤ}
  {X : IntTable a d} {ha : 0 < a} {i : Fin (blocks a T)}

def transferLog (p q : ℕ) (x : Fin d → ℤ) (j : Fin d) : Log :=
  [none,none,some (.read (p+j.val) (x j)),none,some (.write (q+j.val) (x j))]

def rowLog (p q : ℕ) (x : Fin d → ℤ) : Log :=
  List.replicate 5 none ++ loopLog (transferLog p q x) d le_rfl

/-- Decreasing countdown value j visits increasing destination row t. -/
def roundLog (p q : ℕ) (ha : 0 < a) (X : IntTable a d) (i : Fin (blocks a T))
    (j : Fin T) : Log :=
  let t : Fin T := ⟨T-(j.val+1),by omega⟩
  let r := Split.index ha i t
  rowLog (p+r.val*d) (q+t.val*d) (X r) ++ List.replicate 5 none

def padLog (p q : ℕ) (ha : 0 < a) (X : IntTable a d) (i : Fin (blocks a T)) : Log :=
  List.replicate 4 none ++ loopLog (roundLog p q ha X i) T le_rfl

theorem rowLog_length (p q : ℕ) (x : Fin d → ℤ) : (rowLog p q x).length = rowTicks d := by
  rw [rowLog,List.length_append,List.length_replicate,loopLog_length (ticks := 5) (fun _ => rfl)]
  rfl

theorem roundLog_length (p q : ℕ) (ha : 0 < a) (X : IntTable a d) (i : Fin (blocks a T))
    (j : Fin T) : (roundLog p q ha X i j).length = rowTicks d+5 := by
  simp only [roundLog,List.length_append,rowLog_length,List.length_replicate]

theorem padLog_length (p q : ℕ) (ha : 0 < a) (X : IntTable a d) (i : Fin (blocks a T)) :
    (padLog p q ha X i).length = padTicks T d := by
  rw [padLog,List.length_append,List.length_replicate,loopLog_length (roundLog_length p q ha X i)]
  rfl

theorem transfer_accesses (hp : 256 < p) (j : Fin d) (h : Copying p q x (j.val+1) m) :
    Observed (block transferOps) m (transferLog p q x j) := by
  apply Observed.ops _ (by simp [transferOps,Named.Op.lower])
  have ne : p+j.val ≠ 24 ∧ p+j.val ≠ 26 := by omega
  have a : ((p : ℤ)+j.val).toNat = p+j.val := by omega
  have b : ((q : ℤ)+j.val).toNat = q+j.val := by omega
  simp [transferOps,transferLog,blockLog,Named.Op.lower,Op.instruction,Op.eval,
    indirect,Finsupp.update_apply,h.args.count,h.args.one,h.args.src,h.args.dst,
    a,b,ne,h.source j]

theorem round_accesses (lay : Space W p q a T d) (wide : FitsTable (W.env 0).width X)
    (j : Fin T) (h : Padding p q ha X i (j.val+1) m) :
    Observed padBody m (roundLog p q ha X i j) := by
  let t : Fin T := ⟨T-(j.val+1),by omega⟩
  let r := Split.index ha i t
  have hp := lay.high
  have sep := lay.sep
  have upper := lay.upper
  have rt := Edge.row_end r d
  have tt := Edge.row_end t d
  have srcEnd : p+r.val*d+d ≤ q := by omega
  have dstEnd : q+t.val*d+d ≤ W.hi := by omega
  obtain ⟨v,init,args⟩ := address_exact lay.room (r.isLt.le.trans lay.len)
    (t.isLt.le.trans lay.side) (by omega) dstEnd h.live.one h.live.offset h.live.pointer
    h.input.args.source h.input.dim h.input.args.target
  have first : Copying (p+r.val*d) (q+t.val*d) (X r) d v := by
    refine ⟨args,fun k => (init.frame _ (by rw [mem_rg]; omega)).trans (h.input.data r k),?_⟩
    intro k hk
    omega
  have head : Observed (block addressOps) m (List.replicate 5 none) :=
    Observed.ops _ (by simp [addressOps,Named.Op.lower]) rfl
  have obs : Observed rowText m (rowLog (p+r.val*d) (q+t.val*d) (X r)) :=
    head.seq init rfl (Observed.countdown (reg := 26) (I := Copying (p+r.val*d) (q+t.val*d) (X r))
      (f := transferLog (p+r.val*d) (q+t.val*d) (X r)) (ticks := 5) (fun _ => rfl)
      (fun _ _ inv => inv.args.count) (fun _ _ inv => inv.control (by omega) (by omega))
      (fun _ _ hn inv => Copying.step (by omega) (by omega) dstEnd (wide r) hn inv)
      (fun k _ inv => transfer_accesses (by omega) k inv) first)
  obtain ⟨u,row,_⟩ := row_exact hp (r.isLt.le.trans lay.len) (t.isLt.le.trans lay.side)
    srcEnd dstEnd h.live.one h.live.offset h.live.pointer h.input.args.source
    h.input.dim h.input.args.target (h.input.data r) (wide r)
  have tail : Observed (block Chunks.advanceOps) u (List.replicate 5 none) :=
    Observed.ops _ (by simp [Chunks.advanceOps,Named.Op.lower]) rfl
  exact obs.seq row (rowLog_length ..) tail

theorem pad_accesses (ha : 0 < a) (ht : 0 < T) (lay : Space W p q a T d)
    (input : PadInput p q X i m) (wide : FitsTable (W.env 0).width X) :
    Observed padText m (padLog p q ha X i) := by
  obtain ⟨v,init,live⟩ := start_exact lay ha ht (i := i) input.args
  have first : Padding p q ha X i T v := by
    refine ⟨input.keep lay (init.frame.mono (low_subset ..)),by rw [Nat.sub_self]; exact live,?_⟩
    intro k hk
    omega
  have head : Observed (block startOps) m (List.replicate 4 none) :=
    Observed.ops _ (by simp [startOps,Named.Op.lower]) rfl
  exact head.seq init rfl (Observed.countdown (reg := 21) (I := Padding p q ha X i)
    (roundLog_length p q ha X i) (fun _ _ inv => inv.live.remaining)
    (fun _ _ inv => inv.control lay) (fun _ _ hj inv => inv.step lay wide hj)
    (fun j _ inv => round_accesses lay wide j inv) first)

#print axioms pad_accesses

end CVPRelease.FullTile
