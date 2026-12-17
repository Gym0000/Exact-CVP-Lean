import ExactCVP.ReleaseCacheRAMRun

/-! # The actual column loads and matrix stores in the caller's trace -/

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

/-- Convert a descending countdown index to a forward column or row. -/
def forward (j : Fin n) : Fin n := ⟨n-(j.val+1),by omega⟩

def pairLog (p q a : ℕ) (X : Data m n) (S : Table m n) (i j : Fin n) : Log :=
  dotLog (p+i.val*m) (q+j.val*m) (S.cols i) (X j) ++
    [some (.write (a+i.val*n+j.val) (dot (S.cols i) (X j))),none,none,none]

def lineLog (p q a : ℕ) (X : Data m n) (y : Column m) (S : Table m n) (i : Fin n) : Log :=
  [none,none] ++ (loopLog (fun j => pairLog p q a X S i (forward j)) n le_rfl ++
    dotLog (p+i.val*m) (q+n*m) (S.cols i) y)

theorem pairLog_length (p q a : ℕ) (X : Data m n) (S : Table m n) (i j : Fin n) :
    (pairLog p q a X S i j).length = dotTicks m + 4 := by
  rw [pairLog,List.length_append,dotLog_length]
  rfl

theorem lineLog_length (p q a : ℕ) (X : Data m n) (y : Column m) (S : Table m n)
    (i : Fin n) : (lineLog p q a X y S i).length = lineTicks m n := by
  rw [lineLog,List.length_append,List.length_append,
    loopLog_length (ticks := dotTicks m + 4) (fun _ => pairLog_length ..),dotLog_length]
  rfl

theorem pair_accesses (lay : Layout W p q a m n) (size : Size W w D X y S)
    (i j : Fin n) (h : Scan p q a X y S i (j.val+1) s) :
    Observed pairText s (pairLog p q a X S i (forward j)) := by
  let l := forward j
  have args : DotInput (p+i.val*m) (q+l.val*m) (S.cols i) (X l) s :=
    ⟨h.data.dim,h.pivot,h.src,h.data.ys.col i,h.data.xs.col l⟩
  have bounds := lay.pair i l.val l.isLt.le
  have obs := dot_accesses bounds args (size.vs i) (size.xs.1 l) size.wide
  obtain ⟨v,path,out⟩ := dot_exact bounds args (size.vs i) (size.xs.1 l)
    (dot_fits lay.dim size.wide)
  have dst : v 33 = ((a+i.val*n+l.val : ℕ) : ℤ) :=
    (path.frame 33 (by rw [mem_dotWrites]; omega)).trans h.dst
  refine obs.seq path (dotLog_length ..) ?_
  apply Observed.ops _ (by simp [putOps,Named.Op.lower])
  simp only [putOps,blockLog,Named.Op.lower,instruction,indirect,bank_address_zero,dst,out.value,
    Int.toNat_natCast]
  rfl

theorem line_accesses (lay : Layout W p q a m n) (h : Sources p q X y S s)
    (size : Size W w D X y S) (i : Fin n)
    (pivot : s 211 = ((p+i.val*m : ℕ) : ℤ)) (dst : s 33 = ((a+i.val*n : ℕ) : ℤ)) :
    Observed lineText s (lineLog p q a X y S i) := by
  obtain ⟨v,start,cnt,src⟩ := reset_exact lay h
  have sub : ({40,212} : Finset ℕ) ⊆ lineWrites (a+i.val*n) n := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rw [mem_line]
    omega
  have init : Scan p q a X y S i n v := by
    refine ⟨h.keep lay (start.frame.mono (sub.trans (line_sub a i)))
      (start.frame 30 (by decide)) (start.frame 32 (by decide)),
      (start.frame 211 (by decide)).trans pivot,cnt,?_,?_,?_⟩
    · simpa using src
    · simpa using (start.frame 33 (by decide)).trans dst
    · intro j hj
      omega
  have ctrl : ctl ∈ lineWrites (a+i.val*n) n := mem_line.mpr (.inl (.inr (.inr rfl)))
  obtain ⟨z,loop,out,_⟩ := ExactRun.countdown (r := r[40]) (b := pairText)
    (ticks := dotTicks m + 4) (I := Scan p q a X y S i) lay.room ctrl lay.count
    (fun _ _ g => g.count) (fun _ _ g => g.control lay)
    (fun _ _ hk g => g.step lay size hk) init
  have args : DotInput (p+i.val*m) (q+n*m) (S.cols i) y z :=
    ⟨out.data.dim,out.pivot,out.src,out.data.ys.col i,out.data.xs.target⟩
  have first : Observed (block resetOps) s [none,none] :=
    Observed.ops _ (by simp [resetOps,Named.Op.lower]) rfl
  have len := fun j : Fin n => pairLog_length p q a X S i (forward j)
  have scan := Observed.countdown (reg := r[40]) (b := pairText)
    (I := Scan p q a X y S i) (f := fun j => pairLog p q a X S i (forward j))
    len (fun _ _ g => g.count) (fun _ _ g => g.control lay)
    (fun _ _ hk g => g.step lay size hk) (fun j _ g => pair_accesses lay size i j g) init
  exact first.seq start rfl (scan.seq loop (loopLog_length len n le_rfl)
    (dot_accesses (lay.pair i n le_rfl) args (size.vs i) size.xs.2 size.wide))

#print axioms pair_accesses
#print axioms line_accesses
end CVPRelease.CacheRAM
