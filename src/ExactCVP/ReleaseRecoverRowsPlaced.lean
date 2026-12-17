import ExactCVP.ReleaseRecoverRowsLoop

/-! # Composable and arbitrarily placed decoder certificates

The bound depends on absolute code placement, the original pad, the two
potentially zero-stride row counts, and a signed source width. Actual
charges are differences of machine clocks.
-/
namespace CVPRelease.RecoverRows

open Spec (Coeff)
open CVP.Checks.AVW.Vectors (TripleIndex)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits, Program → Prog, State → Cpu, run → runRAM
open Edge (ExactRun)

variable {a b c n q w pad : ℕ} {R : Twice.Tables n a b c} {h : Coeff n}
  {p : TripleIndex a b c} {m u : Mem} {W : Window}
variable {D : Arrays n a b q} {L : Bases}
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp, writeAddress → writeAddr
open LinftySVP.Algorithm renaming addressBits → addrBits

open VerifyBlock (bitCount bitCount_eq)
variable {s t : Cpu} {H : Prog}

def read (L : Bases) (n : ℕ) (m : Mem) : Coeff n := fun i => m (L.dst + i.val)

structure Ready (L : Bases) (pad w : ℕ) (D : Arrays n a b q) (R : Twice.Tables n a b c)
    (h : Coeff n) (m : Mem) : Prop where
  layout : Layout L pad n a b c q
  width : Width D R h w
  represents : Represents D R
  data : Resident L D R h m

theorem Ready.prior (x : Ready L pad w D R h m)
    (eq : ∀ j, 257 ≤ j → j < pad → u j = m j) : Ready L pad w D R h u :=
  { x with data := x.data.prior x.layout eq }

structure Output (L : Bases) (pad w : ℕ) (D : Arrays n a b q) (R : Twice.Tables n a b c)
    (h : Coeff n) (p : TripleIndex a b c) (m u : Mem) : Prop where
  stored : Edge.RowAt u L.dst (R.decode h p)
  words : read L n u = R.decode h p
  done : u 20 = 0
  control : u 256 = 1
  frame : SameOutside (writes L n) m u
  data : Ready L pad w D R h u
  selected : Incumbent.TripleAt p u
  frontier : u 111 = m 111
  tail : ∀ j, pad ≤ j → u j = m j
  clean : ∀ F, pad ≤ F → Guest.Clean F m → Guest.Clean F u

theorem decoder (x : Ready L pad w D R h m) (sel : Incumbent.TripleAt p m) :
    ∃ u, ExactRun (window pad q c w) text m u (ticks n) (writes L n) ∧
      Output L pad w D R h p m u := by
  obtain ⟨u,path,out,count,ctrl⟩ :=
    exact_run x.layout (room ..) x.width x.represents x.data sel
  obtain ⟨front,tail,keep,_⟩ := preserve x.layout path.frame
  exact ⟨u,path,out,funext out,count,ctrl,path.frame,
    {x with data := x.data.keep x.layout path.frame},select_keep x.layout path.frame sel,
    front,tail,keep⟩

theorem runs (x : Ready L pad w D R h m) (sel : Incumbent.TripleAt p m) :
    RSA.RAM.Lib.Compose.Runs (window pad q c w) text m (ticks n) (writes L n)
      (Output L pad w D R h p m) := by
  obtain ⟨_,path,out⟩ := decoder x sel
  exact path.runs out

def logWidth (pad q c pc : ℕ) :=
  bitCount pad + bitCount q + bitCount c + bitCount pc + 7

def unitCost (w A : ℕ) := 1 + 3*A + Nat.pow (w+A+6) 2

def budget (n pad q c w pc : ℕ) : Adaptive.Charge :=
  ⟨ticks n,unitCost w (logWidth pad q c pc) * ticks n⟩

theorem logWidth_eq (pad q c pc : ℕ) :
    logWidth pad q c pc = pad.size + q.size + c.size + pc.size + 7 := by
  simp only [logWidth,bitCount_eq]
  rfl

theorem cost_bound (pad q c w pc : ℕ) :
    let W := window pad q c w
    let A := logWidth pad q c pc
    (W.env (pc+62)).width ≤ w+A+5 ∧ W.unit (pc+62) ≤ unitCost w A := by
  have bound : addrBits (max (max pad (max q c)) (pc+62)) ≤ logWidth pad q c pc := by
    have endSize : (pc+62).size ≤ max pc.size 6 + 1 := WalkFinish.sum_size pc 62
    change (max (max pad (max q c)) (pc+62)).size ≤ _
    simp only [Incumbent.max_size,logWidth_eq]
    omega
  simp only [window,Window.env,Window.unit,LinftySVP.Layered.price,unitCost]
  exact ⟨by omega, Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) _)⟩

theorem linear (n pad q c w pc : ℕ) :
    let A := pad.size + q.size + c.size + pc.size + 7
    ticks n = 24*n+39 ∧
    (budget n pad q c w pc).time ≤ (1 + 3*A + (w+A+6)^2) * (39*(n+1)) := by
  simp only [budget,unitCost,logWidth_eq,ticks]
  exact ⟨by omega,Nat.mul_le_mul_left _ (by omega)⟩

structure Return (H : Prog) (L : Bases) (pad w : ℕ) (D : Arrays n a b q)
    (R : Twice.Tables n a b c) (h : Coeff n) (p : TripleIndex a b c) (s t : Cpu) : Prop where
  physical : Incumbent.Return (window pad q c w) (s.pc+62) H s t 62 (ticks n) (writes L n)
  paid : Adaptive.Move H (writes L n) (budget n pad q c w s.pc) s t ⟨ticks n,t.time-s.time⟩
  prefixIn : PrefixIn text s.mem (ticks n) (writes L n)
  bounds : LinkedBounds.PrefixBounds H s (ticks n) (max pad (max q c)) (w+logWidth pad q c s.pc+5)
  result : Output L pad w D R h p s.mem t.mem

theorem placed (x : Ready L pad w D R h s.mem) (sel : Incumbent.TripleAt p s.mem)
    (live : s.halted = false) (here : Guest.Placed H s.pc (code s.pc)) :
    ∃ t, Return H L pad w D R h p s t := by
  obtain ⟨u,path,out⟩ := decoder x sel
  obtain ⟨t,ret,eq⟩ := Incumbent.place (L := s.pc+62) path live here le_rfl
  obtain ⟨bw,unit⟩ := cost_bound pad q c w s.pc
  have time := ret.span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ unit) _)
  exact ⟨t,ret,ret.move le_rfl time,path.writes,ret.span.prefix.mono le_rfl bw,eq.symm ▸ out⟩

theorem Return.run_eq (r : Return H L pad w D R h p s t) :
    runRAM H (ticks n) s = PMF.pure t := r.physical.span.run

theorem Return.time (r : Return H L pad w D R h p s t) :
    t.time ≤ s.time + (budget n pad q c w s.pc).time :=
  Nat.sub_le_iff_le_add'.mp r.paid.bound.2

#print axioms read
#print axioms window
#print axioms budget
#print axioms decoder
#print axioms runs
#print axioms linear
#print axioms placed
#print axioms Return.run_eq
#print axioms Return.time

end CVPRelease.RecoverRows
