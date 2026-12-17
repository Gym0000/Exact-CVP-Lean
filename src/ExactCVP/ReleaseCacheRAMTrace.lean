import ExactCVP.ReleaseCacheRAMAccess

/-! # Every indirect transfer, including zero stores and the diagonal read -/

namespace CVPRelease.CacheRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column Table dot basis)
open GramRAM (Packed Small DotInput DotLayout GramLayout dotText dotTicks dotWrites
  dotWidth dot_bits dot_fits dot_exact mem_dotWrites Placed code)
open Edge (ExactRun RowAt Fits)

variable {W : Window} {s u : Memory} {p q a m n w k : ℕ} {D : ℤ}
  {X : Data m n} {y : Column m} {S : Table m n}

open Edge (Log Observed loopLog loopLog_length)
open Chunks (blockLog indirect)
open GramRAM (dotLog dotLog_length dot_accesses)

def closeLog (a : ℕ) (X : Data m n) (y : Column m) (S : Table m n) (i : Fin n) : Log :=
  [some (.write (targets a n+i.val) (dot (S.cols i) y)),
   some (.write (predecessors a n+i.val) (GramInteger.scale X S i.val i.isLt.le)),
   some (.read (a+i.val*n+i.val) (dot (S.cols i) (X i))),
   some (.write (diagonals a n+i.val) (dot (S.cols i) (X i)))]

def rowLog (p q a : ℕ) (X : Data m n) (y : Column m) (S : Table m n) (i : Fin n) : Log :=
  lineLog p q a X y S i ++ (closeLog a X y S i ++ List.replicate 7 none)

def initLog (a n : ℕ) (D : ℤ) : Log :=
  List.replicate 6 none ++ (List.replicate 5 none ++ [some (.write (denominator a n) D)])

def accessLog (p q a : ℕ) (D : ℤ) (X : Data m n) (y : Column m) (S : Table m n) : Log :=
  initLog a n D ++ loopLog (fun j => rowLog p q a X y S (forward j)) n le_rfl

theorem rowLog_length (p q a : ℕ) (X : Data m n) (y : Column m) (S : Table m n)
    (i : Fin n) : (rowLog p q a X y S i).length = rowTicks m n := by
  rw [rowLog,List.length_append,lineLog_length,List.length_append,List.length_replicate]
  rfl

theorem accessLog_length (p q a : ℕ) (D : ℤ) (X : Data m n) (y : Column m) (S : Table m n) :
    (accessLog p q a D X y S).length = ticks m n := by
  rw [accessLog,List.length_append,
    loopLog_length (ticks := rowTicks m n) (fun _ => rowLog_length ..)]
  rfl

theorem close_accesses {b c d r : ℕ} {t z e : ℤ}
    (lo : 257 < r) (rb : r < b) (bc : b < c) (cd : c < d)
    (target : s 34 = (b : ℤ)) (diag : s 35 = (c : ℤ)) (prev : s 36 = (d : ℤ))
    (load : s 39 = (r : ℤ)) (word : s 220 = t) (old : s 38 = z) (fresh : s r = e) :
    Observed (block closeOps) s
      [some (.write b t),some (.write d z),some (.read r e),some (.write c e)] := by
  apply Observed.ops _ (by simp [closeOps,Named.Op.lower])
  simp [closeOps,blockLog,Named.Op.lower,instruction,eval,indirect,Finsupp.update_apply,
    target,diag,prev,load,word,old,fresh,show 35 ≠ b by omega,show 35 ≠ d by omega,
    show 36 ≠ b by omega,show 38 ≠ b by omega,show 39 ≠ b by omega,
    show 39 ≠ d by omega,show r ≠ b by omega,show r ≠ d by omega]

theorem row_accesses (lay : Layout W p q a m n) (h : Sources p q X y S s)
    (size : Size W w D X y S) (i : Fin n)
    (ptr : Pointers p a m n i.val (k+1) s) (dst : s 33 = ((a+i.val*n : ℕ) : ℤ))
    (old : s 38 = GramInteger.scale X S i.val i.isLt.le) :
    Observed rowText s (rowLog p q a X y S i) := by
  have first := line_accesses lay h size i ptr.pivot dst
  obtain ⟨v,line,done⟩ := line_exact lay h size i ptr.pivot dst
  have low := lay.low
  have top := lay.top
  have lt := Edge.flat_bound i i
  unfold cells at top
  have before : Pointers p a m n i.val (k+1) v :=
    ptr.keep fun x _ => line.frame _ (by rw [mem_line]; omega)
  have ww := dot_fits lay.dim size.wide
  have lo : 257 < a+i.val*n+i.val := by omega
  have rb : a+i.val*n+i.val < targets a n+i.val := by unfold targets; omega
  have bc : targets a n+i.val < diagonals a n+i.val := by unfold diagonals; omega
  have cd : diagonals a n+i.val < predecessors a n+i.val := by unfold predecessors; omega
  have carry := (line.frame 38 (by rw [mem_line]; omega)).trans old
  have obs := close_accesses lo rb bc cd before.target before.diag before.prev before.load
    done.target carry (done.entries i)
  obtain ⟨z,close,_⟩ := close_exact lo rb bc cd (by unfold predecessors diagonals targets; omega)
    before.target before.diag before.prev before.load done.target carry (done.entries i)
    ((dot_bits (size.vs i) size.xs.2).trans ww) (size.scale lay i.isLt.le)
    ((dot_bits (size.vs i) (size.xs.1 i)).trans ww)
  have bump : Observed (block bumpOps) z (List.replicate 7 none) :=
    Observed.ops _ (by simp [bumpOps,Named.Op.lower]) rfl
  exact first.seq line (lineLog_length ..) (obs.seq close rfl bump)

theorem init_accesses (lay : Layout W p q a m n) (h : Input p q a D X y S s) :
    Observed initText s (initLog a n D) := by
  obtain ⟨v,first,_⟩ := start_exact lay h
  obtain ⟨z,next,_,_,_,r⟩ := pointers_exact lay ((first.frame 216 (by decide)).trans h.count)
    ((first.frame 230 (by decide)).trans h.dest)
  have den := (next.frame 231 (by decide)).trans ((first.frame 231 (by decide)).trans h.den)
  have start : Observed (block startOps) s (List.replicate 6 none) :=
    Observed.ops _ (by simp [startOps,Named.Op.lower]) rfl
  have ptr : Observed (block pointersOps) v (List.replicate 5 none) :=
    Observed.ops _ (by simp [pointersOps,Named.Op.lower]) rfl
  refine start.seq first rfl (ptr.seq next rfl ?_)
  apply Observed.ops _ (by simp [saveOps,Named.Op.lower])
  simp [saveOps,blockLog,Named.Op.lower,instruction,indirect,r,den]

/-- At every reachable tick, the actual instruction in the host makes precisely
the transfer recorded here. In particular the second dot operand always comes
from q, including the final target column. -/
theorem accesses (lay : Layout W p q a m n) (input : Input p q a D X y S s)
    (size : Size W w D X y S) :
    Observed text s (accessLog p q a D X y S) := by
  obtain ⟨v,start,init⟩ := init_exact lay input size.den
  refine (init_accesses lay input).seq start rfl ?_
  apply Observed.countdown (reg := r[31]) (b := rowText) (ticks := rowTicks m n)
    (I := Outer p q a D X y S) (f := fun j => rowLog p q a X y S (forward j))
    (fun _ => rowLog_length ..) (fun _ _ h => h.ptr.count) (fun _ _ h => h.control lay)
    (fun _ _ hk h => h.step lay size hk) _ init
  intro j r h
  exact row_accesses lay h.data size (forward j) h.ptr h.dst h.scale

#print axioms accessLog
#print axioms accessLog_length
#print axioms accesses
end CVPRelease.CacheRAM
