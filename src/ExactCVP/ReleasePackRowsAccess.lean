import ExactCVP.ReleasePackRowsRun

/-!
# Indirect accesses in execution order

One log entry per physical instruction. A countdown of j+1 selects row j
in the outer loop and coordinate d-(j+1) in the inner one. All setup,
including exponentiation, has no indirect accesses.
-/

namespace CVPRelease.PackRows

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (Log Observed loopLog loopLog_length ExactRun)
open Chunks (Access Follows indirect blockLog)
open Split (IntTable)

variable {W : Window} {m : Memory} {src dst p u d w : ℕ} {X : IntTable u d}
  {x : Fin d → ℤ}

def powerLog (w : ℕ) : Log :=
  [none] ++ loopLog (fun _ : Fin w => [none, none, none]) w le_rfl

def setupLog (w : ℕ) : Log := [none, none] ++ (powerLog w ++ List.replicate 6 none)

/-- Index of the coordinate about to be read at the indicated countdown. -/
def forward (j : Fin d) : Fin d := ⟨d-(j.val+1), by omega⟩

def digitLog (p : ℕ) (x : Fin d → ℤ) (j : Fin d) : Log :=
  [some (.read (p + (forward j).val) (x (forward j))), none, none, none, none, none]

def rowLog (p : ℕ) (x : Fin d → ℤ) : Log := loopLog (digitLog p x) d le_rfl

def bodyLog (src dst w : ℕ) (X : IntTable u d) (i : Fin u) : Log :=
  List.replicate 5 none ++ (rowLog (src + i.val*d) (X i) ++
    [none, some (.write (dst+i.val) (keys w X i : ℤ))])

def packLog (src dst w : ℕ) (X : IntTable u d) : Log :=
  setupLog w ++ loopLog (bodyLog src dst w X) u le_rfl

theorem powerLog_length (w : ℕ) : (powerLog w).length = 1 + (w*(3+3)+3) := by
  rw [powerLog, List.length_append, loopLog_length (ticks := 3) (fun _ => rfl)]
  rfl

theorem setupLog_length (w : ℕ) : (setupLog w).length = setupTicks w := by
  rw [setupLog, List.length_append, List.length_append, powerLog_length]
  rfl

theorem rowLog_length (p : ℕ) (x : Fin d → ℤ) : (rowLog p x).length = rowTicks d :=
  loopLog_length (ticks := 6) (fun _ => rfl) d le_rfl

theorem bodyLog_length (src dst w : ℕ) (X : IntTable u d) (i : Fin u) :
    (bodyLog src dst w X i).length = bodyTicks d := by
  rw [bodyLog, List.length_append, List.length_append, rowLog_length]
  rfl

theorem packLog_length (src dst w : ℕ) (X : IntTable u d) :
    (packLog src dst w X).length = packTicks u d w := by
  rw [packLog, List.length_append, setupLog_length, loopLog_length (bodyLog_length src dst w X)]
  rfl

theorem power_accesses (room : 256 < W.hi) (wide : w+1 ≤ (W.env 0).width)
    (x : m 20 = (w : ℤ)) : Observed Setup.powText m (powerLog w) := by
  have init : Observed (.atom (.const r[21] 1)) m [none] := by
    intro P s _ _ code
    apply Follows.single
    have fetch : P[s.pc]? = some (.const 21 1) := by
      simpa [fragment, locations, Event.instruction, Named.Stmt.lower, Named.Op.lower, Op.instruction]
        using code 0 (by simp [fragment, locations, Named.Stmt.lower])
    rw [fetch]
    rfl
  let I (j : ℕ) (s : Memory) := s 20 = (j : ℤ) ∧ s 21 = (scale (w-j) : ℤ)
  apply init.seq (powerStart_exact m room) rfl
  refine Observed.countdown (reg := 20) (I := I) (ticks := 3) (E := Setup.loopWrites)
    (W := W) (fun _ => rfl) (fun _ _ inv => inv.1) ?_ ?_ ?_ ?_
  · intro j s inv
    simpa [I, Finsupp.update_apply, show ctl = 256 from rfl] using inv
  · intro j s hj inv
    obtain ⟨v, step, vx, va⟩ := double_exact room
      (by omega : w-(j+1)+(j+1)+1 ≤ (W.env 0).width) inv.1 inv.2
    exact ⟨v, step, vx, by rw [show w-j = w-(j+1)+1 by omega]; exact va⟩
  · intro _ _ _
    exact Observed.ops _ (by simp [Setup.doubleOps, Named.Op.lower]) rfl
  · simp [I, Finsupp.update_apply, x, scale_eq]

theorem setup_accesses (lay : Layout W src dst u d) (args : Args m src dst u d w)
    (wide : wordWidth w d ≤ (W.env 0).width) : Observed setupText m (setupLog w) := by
  have hw : w+1 ≤ (W.env 0).width := by unfold wordWidth at wide; omega
  obtain ⟨s, openPath, x, _⟩ := start_exact lay.room hw args.exponent
  obtain ⟨v, pow, _⟩ := power_exact lay.room hw x
  have first : Observed (block startOps) m [none, none] :=
    Observed.ops _ (by simp [startOps, Named.Op.lower]) rfl
  have last : Observed (block prepareOps) v (List.replicate 6 none) :=
    Observed.ops _ (by simp [prepareOps, Named.Op.lower]) rfl
  exact first.seq openPath rfl ((power_accesses lay.room hw x).seq pow (powerLog_length w) last)

theorem row_accesses (high : 256 < p) (last : p+d ≤ W.hi) (hx : Edge.Fits w x)
    (wide : wordWidth w d ≤ (W.env 0).width) (c : Constants m w)
    (row : Edge.RowAt m p x) (cur : Cursor m d p 0) :
    Observed rowText m (rowLog p x) := by
  have start : Scanning p w x d m := ⟨c, row, by simpa [accum] using cur⟩
  refine Observed.countdown (reg := 23) (I := Scanning p w x) (ticks := 6)
    (f := digitLog p x) (fun _ => rfl) (fun _ _ inv => inv.live.count)
    (fun _ _ inv => inv.control high) (fun _ _ hj inv => inv.round high last hx wide hj)
    ?_ start
  intro j s inv
  apply Observed.ops _ (by simp [hornerOps, Named.Op.lower])
  have ptr : (s 24).toNat = p + (forward j).val := by rw [inv.live.ptr, Int.toNat_natCast]; rfl
  simp [hornerOps, blockLog, Named.Op.lower, Op.instruction, indirect, ptr, inv.row (forward j), digitLog]

theorem body_accesses (i : Fin u) (lay : Layout W src dst u d)
    (s : Filling src dst w X (i.val+1) m) (hx : Edge.FitsTable w X)
    (wide : wordWidth w d ≤ (W.env 0).width) :
    Observed rowBody m (bodyLog src dst w X i) := by
  obtain ⟨v, first, idx, cur⟩ := open_exact i lay s.input.args s.ready.one s.count
  have c : Constants v w :=
    ⟨(first.frame 21 (by decide)).trans s.ready.bias,
     (first.frame 22 (by decide)).trans s.ready.base, (first.frame 203 (by decide)).trans s.ready.one⟩
  obtain ⟨lo, hi⟩ := lay.row i
  have row : Edge.RowAt v (src + i.val*d) (X i) :=
    fun j => (first.frame _ (by rw [mem_row]; omega)).trans (s.input.table i j)
  have opening : Observed (block openOps) m (List.replicate 5 none) :=
    Observed.ops _ (by simp [openOps, Named.Op.lower]) rfl
  have reads := row_accesses lo hi (hx i) wide c row cur
  obtain ⟨t, scan, done⟩ := row_exact lo hi (hx i) wide c row cur
  have index := (scan.frame 20 (by decide)).trans idx
  have dest := (scan.frame 200 (by decide)).trans
    ((first.frame 200 (by decide)).trans s.ready.dest)
  have store : Observed (block storeOps) t
      [none, some (.write (dst+i.val) (keys w X i : ℤ))] := by
    apply Observed.ops _ (by simp [storeOps, Named.Op.lower])
    have eff : ((dst : ℤ) + i.val).toNat = dst + i.val := by omega
    simp [storeOps, blockLog, Named.Op.lower, Op.instruction, Op.eval, indirect,
      Finsupp.update_apply, index, dest, eff, done.acc, keys]
  exact opening.seq first rfl (reads.seq scan (rowLog_length ..) store)

/-- The log describes the fetched opcode in every supported state of
every prefix in any embedding of the returning text. -/
theorem pack_accesses (lay : Layout W src dst u d) (input : Input src dst w X m)
    (hx : Edge.FitsTable w X) (wide : wordWidth w d ≤ (W.env 0).width) :
    Observed packRows m (packLog src dst w X) := by
  obtain ⟨s, setup, ready, count⟩ := setup_exact lay input.args wide
  have start : Filling src dst w X u s :=
    ⟨input.keep lay (setup.frame.mono Finset.subset_union_left), ready, count, fun i hi => by omega⟩
  exact (setup_accesses lay input.args wide).seq setup (setupLog_length _)
    (Observed.countdown (reg := 20) (I := Filling src dst w X) (bodyLog_length src dst w X)
      (fun _ _ inv => inv.count) (fun _ _ inv => inv.control lay)
      (fun _ _ hj inv => inv.round lay hx wide hj)
      (fun i _ inv => body_accesses i lay inv hx wide) start)

#print axioms pack_accesses

end CVPRelease.PackRows
