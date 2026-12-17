import ExactCVP.ReleaseMoveOneReuse

/-! # Optional fixed continuation for another draw of the same height -/

namespace CVPRelease.MoveOne

open LinftySVP.Algorithm (Memory Program State bits addressBits run WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPRelease.Flow (Exit)
open Spec (Basis Coeff)
open MatVec (Mat)
open CVP.Parameters (Cost)

/-- Read the real wire length l, form p+l+2*(l*l+1) and restore the saved
inputs. The rank in 210 is already correct on all three arms. -/
def resetOps : Ops :=
  [.load r[21] r[204], .const r[20] 1, .mul r[22] r[21] r[21],
   .add r[22] r[22] r[20], .add r[22] r[22] r[22],
   .add r[212] r[204] r[21], .add r[212] r[212] r[22],
   .mul r[211] r[246] r[20], .mul r[100] r[240] r[20],
   .mul r[101] r[241] r[20], .mul r[102] r[243] r[20],
   .mul r[103] r[244] r[20], .mul r[104] r[245] r[20]]

def resetText : Text := block resetOps
def resetProgram (pc : ℕ) : Program := fragment ctl (lowered resetText) pc
def resetWrites : Finset ℕ := {20,21,22,100,101,102,103,104,211,212}

theorem reset_size : (lowered resetText).size = 13 := rfl
theorem reset_det : coinFree (lowered resetText) = true := rfl

theorem frontier_eq (d l : ℕ) : Issued.frontier d l = d+l+(l*l+1+(l*l+1)) := by
  unfold Issued.frontier Issued.dst Issued.out ShortBits.cap
  omega

variable {P b o m n h u l : ℕ} {a : Memory} {W : Window} {e : ℤ}
  {X : Mat m n} {A : Basis m n} {H S : Program} {s : State} {ν : PMF (Exit (Coeff n))}
  {τ : Cost} {j : Exit (Coeff n)}

theorem reset_safe (d : Arena P b o m n) (w : Reusable P b o m n h u e a)
    (header : a (p P m n h) = (l : ℤ)) (hi : Issued.frontier (p P m n h) l ≤ W.hi)
    (wide : bits e + u.size ≤ W.width) : safeBlock W resetOps a := by
  rw [frontier_eq] at hi
  have := d.sourceEnd
  have := d.outputEnd
  have := d.high
  have := MoveInit.length_formula n h
  have ht : 258 ≤ p P m n h ∧ h ≤ p P m n h ∧ m ≤ p P m n h ∧ P ≤ p P m n h := by
    unfold p r z MoveInit.next MoveInit.q MoveInit.r
    omega
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wh := address_word (w := W) (i := h) (by omega)
  have wm := address_word (w := W) (i := m) (by omega)
  have wb := address_word (w := W) (i := b) (by omega)
  have wo := address_word (w := W) (i := o) (by omega)
  have wp := address_word (w := W) (i := p P m n h) (by omega)
  have wl := address_word (w := W) (i := l) (by omega)
  have w₁ := address_word (w := W) (i := l*l) (by omega)
  have w₂ := address_word (w := W) (i := l*l+1) (by omega)
  have w₃ := address_word (w := W) (i := l*l+1+(l*l+1)) (by omega)
  have w₄ := address_word (w := W) (i := p P m n h+l) (by omega)
  have w₅ := address_word hi
  have we := data_word (w := W) (show bits e ≤ W.width by omega)
  have wu := data_word (w := W) (show bits (u : ℤ) ≤ W.width by change u.size ≤ _; omega)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] at w₁ w₂ w₃ w₄ w₅
  simp at wh wm wb wo wp wl wu
  simp [resetOps,safeBlock,safeOp,lower,instruction,eval,operands,memoryAddresses,
    Finsupp.update_apply,w.bank,header,w.height,w.reserved.rows,w.reserved.matrix,
    w.reserved.scale,w.reserved.exponent,w.reserved.output,one,wh,wm,wb,wo,wp,wl,
    w₁,w₂,w₃,w₄,we,wu]
  omega

theorem reset_exact (d : Arena P b o m n) (w : Reusable P b o m n h u e a)
    (header : a (p P m n h) = (l : ℤ)) (hi : cursor a ≤ W.hi) (wide : bits e + u.size ≤ W.width) :
    ∃ t, Edge.ExactRun W resetText a t 13 resetWrites ∧
      MoveInit.Entry t (cursor a) n h ∧ Caller m b u o e t := by
  rw [cursor,w.bank,Int.toNat_natCast,header,Int.toNat_natCast] at hi
  have safe := reset_safe d w header hi wide
  have wr : writesIn resetWrites resetOps a := by
    simp [writesIn,resetWrites,resetOps,lower,writeAddress]
  refine ⟨_,Edge.ExactRun.ofBlock _ safe wr,⟨?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩⟩
  all_goals simp [resetOps,evalBlock,lower,eval,Finsupp.update_apply,w.bank,header,w.height,
    w.rank,w.reserved.rows,w.reserved.matrix,w.reserved.scale,w.reserved.exponent,
    w.reserved.output,cursor,frontier_eq]

def resetWindow (P h u : ℕ) (e : ℤ) (A : Basis m n) :=
  DenomRAM.window (limit P h A) (bits e + u.size)

/-- No host-side register edits are needed between successive images. -/
theorem Run.reset (g : Run H S s P b o u h e X A τ ν) (hj : j ∈ ν.support)
    (site : At H j.state.pc (resetProgram j.state.pc)) :
    ∃ t, QueryRAM.Returned (resetWindow P h u e A) H j.state t resetText 13 13 resetWrites ∧
      t.pc = j.state.pc + 13 ∧ WellFormed t ∧
      Entry (MoveOne.cursor j.state.mem) b o u h e X t.mem ∧
      Edge.RowAt t.mem o j.value ∧ (∀ i ≥ 258, t.mem i = j.state.mem i) ∧
      P < MoveOne.cursor j.state.mem ∧ MoveOne.cursor j.state.mem ≤ P + increment h A := by
  obtain ⟨w,header⟩ := g.reusable hj
  obtain ⟨lt,bd,clean⟩ := g.cursor hj
  have old := g.result hj
  have d := g.entry.arena
  obtain ⟨a,path,entry,caller⟩ := reset_exact (W := resetWindow P h u e A) d w header
    (bd.trans (limit_eq P h A).ge) le_rfl
  obtain ⟨t,mem,pc,_,span⟩ := path.steps j.state rfl
  subst a
  have law := (span H old.live site _ le_rfl).run
  have ret := IssuedClip.billed path reset_det old.live site law le_rfl
  have keep (i : ℕ) (hi : 258 ≤ i) : t.mem i = j.state.mem i := by
    apply ret.frame
    simp only [resetWrites,Finset.mem_insert,Finset.mem_singleton]
    omega
  have := d.high
  have := d.sourceHigh
  have := d.outputHigh
  exact ⟨t,ret,pc,ret.well old.well,⟨⟨d.sourceHigh,d.outputHigh,d.sourceEnd.trans lt.le,
    d.outputEnd.trans lt.le,d.apart⟩,entry,caller,
    fun i j => (keep _ (by omega)).trans (old.left i j),
    fun i hi => (keep _ (by omega)).trans (clean i hi)⟩,
    fun i => (keep _ (by omega)).trans (old.row i),keep,lt,bd⟩

#print axioms resetProgram
#print axioms Run.reset

end CVPRelease.MoveOne
