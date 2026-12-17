import ExactCVP.ReleaseShearMatrixRAMSetup

/-! # Exact doubling loop and persistent registers -/

namespace CVPRelease.ShearMatrixRAM

open CVP.BinaryFiber CVP.CircleKeys
open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun Observed Log)
open Chunks (Access Follows indirect blockLog)

variable {a : Request} {W : Window} {s u : Memory}

def doubleOps : Ops :=
  [.sub r[20] r[20] r[22], .add r[21] r[21] r[21]]

def prepare : Text :=
  .seq (block sizeOps) (.seq (block blockOps)
    (.seq (block cycleOps) (.whilePos r[20] (block doubleOps))))

def prepareLog (a : Request) : Log :=
  idle 6 ++ (idle 6 ++ (idle 4 ++ Edge.loopLog (fun _ : Fin a.exponent => idle 2) _ le_rfl))

def prepareTicks (a : Request) := 6 + (6 + (4 + (a.exponent*5 + 3)))

structure Ready (a : Request) (s : Memory) extends Prepared a s where
  power : s 21 = a.power

def powWrites : Finset ℕ := {20,21,256}

theorem pow_sub : powWrites ⊆ scratch := by decide

theorem Prepared.preserve (h : Prepared a s) (l : Layout a W)
    (fr : SameOutside powWrites s u) : Prepared a u :=
  ⟨h.toSizes.frame l pow_sub (by intro i h1 h2; simp [powWrites]; omega) fr,
   (fr 29 (by decide)).trans h.cut⟩

def Doubling (a : Request) (i : ℕ) (s : Memory) : Prop :=
  Prepared a s ∧ s 20 = (i : ℤ) ∧ s 21 = ((2^(a.exponent-i) : ℕ) : ℤ)

theorem double_step (l : Layout a W) (i : Fin a.exponent)
    (h : Doubling a (i.val+1) s) :
    ∃ u, Trace W (block doubleOps) s u 2 powWrites (idle 2) ∧ Doubling a i.val u := by
  obtain ⟨r,c,p⟩ := h
  have room := l.room
  have wide := l.wide
  have exp := a.exp_le
  have wc : bits (s 20) ≤ (W.env 0).width := by
    rw [c, Setup.bits_nat]
    exact (Setup.size_self _).trans (by omega)
  have wp : bits (s 21) ≤ (W.env 0).width := by
    rw [p, Setup.bits_nat, Nat.size_pow]
    omega
  have w1 : bits (s 22) ≤ (W.env 0).width := by rw [r.one]; exact l.one
  have safe : safeBlock W doubleOps s := by
    simp [doubleOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
      operands, Finsupp.update_apply, wc, wp, w1]
    omega
  have wr : writesIn powWrites doubleOps s := by
    simp [doubleOps, writesIn, Named.Op.lower, writeAddress, powWrites]
  have tr := Trace.ofOps doubleOps safe wr (l := idle 2) (by rfl)
  refine ⟨_,tr,r.preserve l tr.frame,?_,?_⟩
  · simp [doubleOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, r.one, c]
  · rw [show a.exponent - i.val = a.exponent - (i.val+1) + 1 by omega, pow_succ]
    simp [doubleOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, p, mul_two]

theorem prepare_run (l : Layout a W) (h : Input a s) :
    ∃ u, Trace W prepare s u (prepareTicks a) (writes a) (prepareLog a) (a.exponent+1) ∧ Ready a u := by
  obtain ⟨v,x,hv⟩ := size_run l h
  obtain ⟨t,y,ht,blocks⟩ := block_run l hv
  obtain ⟨b,z,hb,exp,one⟩ := cycle_run l ht blocks
  have initial : Doubling a a.exponent b := ⟨hb,exp,by simp [one]⟩
  have stable : ∀ i m, Doubling a i m → Doubling a i (m.update ctl 1) := by
    rintro i m ⟨r,c,p⟩
    refine ⟨r.preserve l ((SameOutside.refl _ _).update (by decide) 1),?_,?_⟩ <;>
      simp [Finsupp.update_apply, show ctl = 256 from rfl, c, p]
  have wd : ∀ i ≤ a.exponent, bits (i : ℤ) ≤ (W.env 0).width := by
    intro i hi
    rw [Setup.bits_nat]
    exact (Setup.size_self _).trans (hi.trans (a.exp_le.trans (by have := l.wide; omega)))
  obtain ⟨u,tr,r,_,done⟩ := Trace.countdown (r := r[20]) (I := Doubling a)
    (f := fun _ => idle 2) (E := powWrites) (k := 2) l.room (by decide) wd (fun _ => rfl)
    (fun _ _ g => g.2.1) stable (fun i _ g => double_step l i g) initial
  have path := (x.seq (y.seq (z.seq (tr.enlarge pow_sub)))).enlarge (scratch_sub (a := a))
  simp only [Nat.zero_add] at path
  exact ⟨u,path,r,done⟩

/-- Only working registers, control and the three buffers may change
during the scans. -/
def scanWrites (a : Request) := work ∪ buffers a

theorem scan_sub : scanWrites a ⊆ writes a := Finset.union_subset_union work_sub Finset.Subset.rfl

theorem Ready.frame (h : Ready a s) (l : Layout a W)
    (f : SameOutside (scanWrites a) s u) : Ready a u := by
  have e (i : ℕ) (lo : 21 ≤ i) (hi : i ≤ 29) : u i = s i := by
    apply f
    rw [scanWrites, Finset.mem_union, mem_work]
    rintro (g|g)
    · omega
    · have := l.high g
      omega
  exact ⟨⟨⟨h.toInput.frame l (f.mono scan_sub),
    (e 22 (by decide) (by decide)).trans h.one,
    (e 23 (by decide) (by decide)).trans h.divisor,
    (e 24 (by decide) (by decide)).trans h.rows,
    (e 25 (by decide) (by decide)).trans h.dimN,
    (e 26 (by decide) (by decide)).trans h.area,
    (e 27 (by decide) (by decide)).trans h.cells⟩,
    (e 29 (by decide) (by decide)).trans h.cut⟩,
    (e 21 (by decide) (by decide)).trans h.power⟩

end CVPRelease.ShearMatrixRAM

