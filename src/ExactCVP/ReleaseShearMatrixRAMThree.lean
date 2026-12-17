import ExactCVP.ReleaseShearMatrixRAMPolynomial

/-! # Three-pointer entry with the lift immediately after the diagonal -/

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

/-- Registers 210–215 hold d, m, J, tape base, square base and diagonal base.
The returned lift address is computed into 216. -/
structure ThreeInput (a : Request) (s : Memory) : Prop where
  dim : s 210 = a.d
  cols : s 211 = a.m
  level : s 212 = a.J
  src : s 213 = a.src
  mat : s 214 = a.mat
  diag : s 215 = a.diag
  tags : Pilot.B.Tagged s a.src (List.ofFn a.tape)
  adjacent : a.lift = a.diag+a.n

def pointerOps : Ops :=
  [.const r[216] 15, .mul r[216] r[216] r[210],
   .add r[216] r[216] r[211], .add r[216] r[215] r[216]]

def threeText : Text := .seq (block pointerOps) text
def threeCode (pc : ℕ) : Program := fragment ctl (lowered threeText) pc
def threeWrites (a : Request) := insert 216 (writes a)
def threeTicks (a : Request) := 4+ticks a

theorem three_clean : coinFree (lowered threeText) = true := rfl
theorem three_size : (lowered threeText).size = 77 := rfl

theorem pointer_run (l : Layout a W) (h : ThreeInput a s) :
    ∃ u, Trace W (block pointerOps) s u 4 {216} (idle 4) ∧ Input a u := by
  have room := l.room
  have wm := small (W := W) (i := a.m) ((Nat.le_add_left ..).trans l.n_le)
  have wq := small ((Nat.le_add_right ..).trans l.diagEnd)
  have wr := address_word l.row_le
  have wn := address_word l.n_le
  simp only [Request.n, Request.rows, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at wr wn
  have safe : safeBlock W pointerOps s := by
    simp [pointerOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,memoryAddresses,
      operands,Finsupp.update_apply,h.dim,h.cols,h.diag,l.wd,wm,wq,wr,wn,l.fifteen]
    omega
  have wrt : writesIn {216} pointerOps s := by
    simp [pointerOps,writesIn,Named.Op.lower,writeAddress]
  have tr := Trace.ofOps pointerOps safe wrt (l := idle 4) rfl
  refine ⟨_,tr,(tr.frame 210 (by decide)).trans h.dim,(tr.frame 211 (by decide)).trans h.cols,
    (tr.frame 212 (by decide)).trans h.level,(tr.frame 213 (by decide)).trans h.src,
    (tr.frame 214 (by decide)).trans h.mat,(tr.frame 215 (by decide)).trans h.diag,
    ?_,fun i => (tr.frame _ ?_).trans (h.tags i)⟩
  · simp [pointerOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,h.dim,h.cols,h.diag,
      h.adjacent,Request.n,Request.rows]
  · have := l.src
    rw [Finset.mem_singleton]
    omega

theorem ThreeInput.frame (h : ThreeInput a s) (l : Layout a W)
    (fr : SameOutside (threeWrites a) s u) : ThreeInput a u := by
  have reg (p : ℕ) (lo : 210 ≤ p) (hi : p ≤ 215) : u p = s p := by
    apply fr
    rw [threeWrites, Finset.mem_insert]
    exact not_or.mpr ⟨by omega,l.reg p (by omega) (by omega)⟩
  refine ⟨(reg 210 le_rfl (by decide)).trans h.dim,
    (reg 211 (by decide) (by decide)).trans h.cols,(reg 212 (by decide) (by decide)).trans h.level,
    (reg 213 (by decide) (by decide)).trans h.src,(reg 214 (by decide) (by decide)).trans h.mat,
    (reg 215 (by decide) le_rfl).trans h.diag, fun i => (fr _ ?_).trans (h.tags i),h.adjacent⟩
  have hi : i.val < a.area := by simpa using i.isLt
  have lo := l.src
  have hs := Finset.disjoint_left.mp l.source (in_range hi)
  rw [threeWrites,Finset.mem_insert,writes,Finset.mem_union,mem_scratch]
  exact not_or.mpr ⟨by omega,not_or.mpr ⟨by omega,hs⟩⟩

theorem three_exact (l : Layout a W) (h : ThreeInput a s) :
    ∃ u, Trace W threeText s u (threeTicks a) (threeWrites a) (idle 4 ++ schedule a) (rounds a) ∧
      Output a u ∧ Ready a u := by
  obtain ⟨v,first,hv⟩ := pointer_run l h
  obtain ⟨u,path,out⟩ := exact_run l hv
  have sub : ({216} : Finset ℕ) ⊆ threeWrites a := by simp [threeWrites]
  have full := (first.enlarge sub).seq (path.enlarge (Finset.subset_insert ..))
  rw [Nat.zero_add] at full
  exact ⟨u,full,out.output,out.ready⟩

theorem three_runs (l : Layout a W) (h : ThreeInput a s) :
    Runs W threeText s (threeTicks a) (threeWrites a)
      (fun u => Words a u ∧ u 216 = ((a.diag+a.n : ℕ) : ℤ) ∧ ThreeInput a u) := by
  obtain ⟨u,path,out,ready⟩ := three_exact l h
  exact path.toExactRun.runs ⟨out.words,by rw [ready.lift,h.adjacent],h.frame l path.frame⟩

theorem three_placed {P : Program} {start : State} (l : Layout a W) (h : ThreeInput a start.mem)
    (live : start.halted = false) (entry : At P start.pc (threeCode start.pc)) :
    ∃ z, Trace (window a) threeText start.mem z.mem (threeTicks a) (threeWrites a)
          (idle 4 ++ schedule a) (rounds a) ∧ Output a z.mem ∧ Ready a z.mem ∧
      z.pc = start.pc+77 ∧ z.halted = false ∧
      Span (window a) (start.pc+77) P start z (threeTicks a) ∧
      z.time ≤ start.time + (window a).unit (start.pc+77) * (4+budget a.n a.J) ∧
      (∃ q op, GaussRAM.PriceTrace P start z (threeTicks a) q op ∧
        z.time = start.time + ∑ j ∈ Finset.range (threeTicks a),
          LinftySVP.Algorithm.instructionCost (q j).mem (op j)) ∧
      ∀ i ≤ threeTicks a, ∀ v ∈ (run P i start).support,
        SameOutside (threeWrites a) start.mem v.mem ∧ ThreeInput a v.mem := by
  obtain ⟨u,path,out⟩ := three_exact l.tight h
  obtain ⟨z,mem,pc,alive,sp⟩ := path.steps start rfl
  have cert := sp P live entry (start.pc+77) (by rw [three_size])
  obtain ⟨q,op,tr⟩ := WeighAll.trace_of_steps three_clean path.steps live entry cert.run
  refine ⟨z,mem.symm ▸ path,mem.symm ▸ out.1,mem.symm ▸ out.2,pc,alive live,cert,
    cert.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left (ticks_le a) 4)) _),
    ⟨q,op,tr,tr.time⟩,?_⟩
  intro i hi v hv
  have fr := (path.writes P start rfl live entry).frame _ hi _ hv
  exact ⟨fr,h.frame l fr⟩

end CVPRelease.ShearMatrixRAM

