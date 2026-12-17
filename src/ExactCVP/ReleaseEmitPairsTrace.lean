import ExactCVP.ReleaseEmitPairsCode
import ExactCVP.ReleaseEmitPairsLocal

/-!
# Joint execution and opcode observations

The execution and observation lemmas below share one induction invariant.
Each block supplies the actual sequence of indirect instructions, including
their transferred words. The observer adds no instructions to the text.
-/

namespace CVPRelease.EmitPairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVP.IntegerAveraging Chronology
open Edge (Log Observed ExactRun loopLog)
open Chunks (Access blockLog indirect)

abbrev Mem := LinftySVP.Algorithm.Memory

structure Trace (W : Window) (t : Text) (m v : Mem) (k : ℕ) (E : Finset ℕ) (l : Log) : Prop
    extends ExactRun W t m v k E where
  observed : Observed t m l
  length : l.length = k
  reads : LocalIn t m k

namespace Trace

variable {W : Window} {t b : Text} {m v z : Mem} {k j : ℕ} {E F : Finset ℕ} {l r : Log}

theorem ops (os : Ops) (safe : safeBlock W os m) (stores : writesIn E os m)
    (det : ∀ op ∈ os, ∀ a, op.lower bank 0 ≠ .fairBit a)
    (log : blockLog os m = l) (len : l.length = os.length) :
    Trace W (block os) m (evalBlock os m) os.length E l :=
  ⟨ExactRun.ofBlock os safe stores, Observed.ops os det log, len, LocalIn.ops os safe⟩

theorem enlarge (a : Trace W t m v k E l) (sub : E ⊆ F) : Trace W t m v k F l :=
  ⟨a.toExactRun.enlarge sub, a.observed, a.length, a.reads⟩

theorem seq (a : Trace W t m v k E l) (c : Trace W b v z j E r) :
    Trace W (.seq t b) m z (k+j) E (l ++ r) :=
  ⟨a.toExactRun.seq c.toExactRun, a.observed.seq a.toExactRun a.length c.observed,
    by rw [List.length_append, a.length, c.length], a.reads.seq a.steps c.reads⟩

theorem countdown {reg : Fin 256} {n cost : ℕ} {f : Fin n → Log} {I : ℕ → Mem → Prop}
    (room : ctl < W.hi) (ctrl : ctl ∈ E) (bound : n ≤ W.hi)
    (len : ∀ i, (f i).length = cost)
    (counter : ∀ j s, I j s → s reg.val = (j : ℤ))
    (stable : ∀ j s, I j s → I j (s.update ctl 1))
    (step : ∀ (i : Fin n) s, I (i.val+1) s →
      ∃ y, Trace W b s y cost E (f i) ∧ I i.val y) (start : I n m) :
    ∃ y, Trace W (.whilePos reg b) m y (n*(cost+3)+3) E (loopLog f n le_rfl) ∧
      I 0 y ∧ y ctl = 1 := by
  have one : ∀ j s, j < n → I (j+1) s → ∃ y, ExactRun W b s y cost E ∧ I j y := by
    intro j s hj inv
    obtain ⟨y, path, next⟩ := step ⟨j,hj⟩ s inv
    exact ⟨y, path.toExactRun, next⟩
  obtain ⟨y, path, done, last⟩ := ExactRun.countdown room ctrl bound counter stable one start
  have obs : Observed (.whilePos reg b) m (loopLog f n le_rfl) := by
    refine Observed.countdown len counter stable one ?_ start
    intro i s inv
    obtain ⟨_, trace, _⟩ := step i s inv
    exact trace.observed
  have fetch : LocalIn (.whilePos reg b) m (n*(cost+3)+3) := by
    refine LocalIn.countdown (W := W) counter stable ?_ start
    intro i s inv
    obtain ⟨v, trace, next⟩ := step i s inv
    exact ⟨v, trace.steps, trace.reads, next⟩
  exact ⟨y, ⟨path, obs, Edge.loopLog_length len n le_rfl, fetch⟩, done, last⟩

end Trace

variable {u n : ℕ}

def averageLog (a b c : ℕ) (x y : ℤ) : Log :=
  [some (.read a x), some (.read b y), none, none, some (.write c ((x+y)/2))]

def columnLog (a b c : ℕ) (x y : Vec n) (k : Fin n) : Log :=
  let j := forward k
  List.replicate 5 none ++ averageLog (a+j.val) (b+j.val) (c+j.val) (x j) (y j)

def rowLog (a b c : ℕ) (x y : Vec n) : Log :=
  loopLog (columnLog a b c x y) n le_rfl

def fetchLog (q : ℕ) (t : Hit u) : Log :=
  [some (.read q t.1.val), none, some (.read (q+1) t.2.1.val), none,
   some (.read (q+2) t.2.2.val)]

def routeLog (a c z D : ℕ) : Log :=
  [none, some (.read a z), none, none, some (.write c ((z / D : ℕ) : ℤ))]

def hitLog (p : Bases) (X : Fin u → Vec n) (R : Fin u → ℕ) (D i : ℕ) (t : Hit u) : Log :=
  List.replicate 4 none ++ (fetchLog (p.hits + 3*i) t ++
    (routeLog (p.r + t.1.val) (p.outR+i) (R t.1) D ++
      (List.replicate 7 none ++ rowLog (p.x + t.2.1.val*n) (p.x + t.2.2.val*n)
        (p.outX + i*n) (X t.2.1) (X t.2.2))))

def bodyLog (p : Bases) (X : Fin u → Vec n) (R : Fin u → ℕ) (hs : List (Hit u))
    (D : ℕ) (k : Fin hs.length) : Log :=
  hitLog p X R D (forward k).val (hs.get (forward k))

def schedule (p : Bases) (X : Fin u → Vec n) (R : Fin u → ℕ) (hs : List (Hit u))
    (D : ℕ) : Log :=
  List.replicate 4 none ++ loopLog (bodyLog p X R hs D) hs.length le_rfl

theorem columnLog_length (a b c : ℕ) (x y : Vec n) (k : Fin n) :
    (columnLog a b c x y k).length = 5 + 5 := rfl

theorem rowLog_length (a b c : ℕ) (x y : Vec n) :
    (rowLog a b c x y).length = rowTicks n :=
  Edge.loopLog_length (columnLog_length a b c x y) n le_rfl

theorem bodyLog_length (p : Bases) (X : Fin u → Vec n) (R : Fin u → ℕ) (hs : List (Hit u))
    (D : ℕ) (k : Fin hs.length) : (bodyLog p X R hs D k).length = bodyTicks n := by
  simp only [bodyLog, hitLog, List.length_append, rowLog_length]
  rfl

theorem schedule_length (p : Bases) (X : Fin u → Vec n) (R : Fin u → ℕ) (hs : List (Hit u))
    (D : ℕ) : (schedule p X R hs D).length = ticks n hs.length := by
  rw [schedule, List.length_append, Edge.loopLog_length (bodyLog_length p X R hs D)]
  rfl

#print axioms Trace.countdown

end CVPRelease.EmitPairs
