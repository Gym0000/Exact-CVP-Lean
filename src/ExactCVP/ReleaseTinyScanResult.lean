import ExactCVP.ReleaseTinyScanLoop

/-! # Return convention and exact ordered list in memory -/

namespace CVPRelease.TinyScan

open LinftySVP.Algorithm (Memory bits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table Vec digits solve)
open Tiny (leafCount)
open ScoreRAM (Traced)
open Edge (RowAt TableAt ExactRun Observed Log)

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {W : Window} {p : Ports} {n w a j : ℕ} {C : Table n} {b : Vec n}
  {s u y : Memory}

variable {m : ℕ} {A : Spec.Basis m n} {t : Fin m → ℚ}

/-- The exit register file is already a score-table descriptor for C and b.
The caller may also use the coefficient and count fields independently. -/
structure Output (p : Ports) (w : ℕ) (C : Table n) (b : Vec n) (s : Memory) : Prop where
  table : ScoreRAM.TableInput p.matrix p.target (base p n) (stop p n) C b (candidates C b) s
  fit : Edge.FitsTable (n * Backsolve.step n (payload n w)) (candidates C b)
  count : s 220 = (leafCount n : ℤ)
  ordinal : s 31 = (leafCount n : ℤ)
  finished : s 30 = 0
  control : s ctl = 1

theorem return_exact (l : Layout W p n) (fit : Fits w C b)
    (h : Inv p C b (leafCount n) s) (ctrl : s ctl = 1) :
    ∃ u, Traced W (block returnOps) s u 3 low [none,none,none] ∧ Output p w C b u := by
  have r := h.ready
  have room := l.room
  have wc := address_word l.count
  have wb := address_word l.baseEnd
  have wp := address_word l.roomEnd
  obtain ⟨count, cut, mat⟩ := h.after (MixedRadix.count_pos n)
  have dest : s 214 = (stop p n : ℤ) := r.dest
  have safe : safeBlock W returnOps s := by
    simp [returnOps, safeBlock, safeOp, -LinftySVP.Search.bits_natCast, Named.Op.lower,
      instruction, eval, operands, memoryAddresses, Finsupp.update_apply,
      count, dest, r.first, r.flag, wc, wb, wp, l.one]
    omega
  have wr : writesIn {214,215,216} returnOps s := by
    simp [returnOps, writesIn, Named.Op.lower, writeAddress]
  let y := evalBlock returnOps s
  have path : Traced W (block returnOps) s y 3 {214,215,216} [none,none,none] :=
    ⟨ExactRun.ofBlock returnOps safe wr, rfl, Observed.ops _ (by simp [returnOps, Named.Op.lower]) rfl⟩
  have all := path.enlarge (show ({214,215,216} : Finset ℕ) ⊆ low by decide)
  have fr := all.frame.mono (low_sub (p := p) (n := n))
  have rows := r.rows.keep l.toSeparate all.frame
  refine ⟨y, all, ⟨⟨⟨(path.frame 210 (by decide)).trans r.input.args.rank,
    (path.frame 211 (by decide)).trans cut, (path.frame 212 (by decide)).trans mat,
    (path.frame 213 (by decide)).trans r.input.args.target, ?_⟩, ?_, ?_⟩,
    matrix_keep l.toSeparate fr r.input.matrix, target_keep l.toSeparate fr r.input.target,
    fun i => rows i.val i.isLt⟩, fit.rows, (path.frame 220 (by decide)).trans count,
    (path.frame 31 (by decide)).trans r.ordinal, (path.frame 30 (by decide)).trans h.off,
    (path.frame ctl (by decide)).trans ctrl⟩ <;>
    simp [y, returnOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      count, dest, r.first, r.flag]

def accessLog (p : Ports) (C : Table n) (b : Vec n) : Log :=
  (List.replicate 6 none ++ Edge.loopLog (passLog p C b) (leafCount n) le_rfl) ++ [none,none,none]

theorem log_length (p : Ports) (C : Table n) (b : Vec n) :
    (accessLog p C b).length = ticks n := by
  rw [accessLog, List.length_append, List.length_append,
    Edge.loopLog_length (f := passLog p C b) (ticks := bodyTicks n) (fun _ => body_length ..)]
  rfl

theorem exact_run (l : Layout W p n) (h : Input p C b s) (fit : Fits w C b)
    (wide : width n w ≤ (W.env 0).width) :
    ∃ u, Traced W text s u (ticks n) (writes p n) (accessLog p C b) ∧ Output p w C b u := by
  obtain ⟨m, init, first⟩ := init_exact l h
  have start : Inv p C b (leafCount n - leafCount n) m := by rwa [Nat.sub_self]
  obtain ⟨z, loop, last, ctrl⟩ := loop_exact l fit wide _ le_rfl start
  obtain ⟨u, ret, out⟩ := return_exact l fit last ctrl
  exact ⟨u, ((init.enlarge low_sub).seq loop).seq (ret.enlarge low_sub), out⟩

theorem Output.values (o : Output p w C b u) (i : Fin (leafCount n)) (j : Fin n) :
    u (base p n + i.val*n + j.val) = solve C b (digits n i.val) n j := o.table.zs i j

theorem Output.words (o : Output p w C b u) :
    WordsAt u (base p n) (zm (Matrix.of (candidates C b))) :=
  Edge.tableAt_iff_words.mp o.table.zs

/-- Interpret only the registers and payload actually returned by the machine. -/
def readRows (s : Memory) (n : ℕ) : List (Vec n) :=
  (List.range (s 215).toNat).map (fun i => Edge.rowView s ((s 214).toNat + i*n) n)

theorem Output.ordered (o : Output p w C b u) :
    readRows u n = (List.range (leafCount n)).map (candidate C b) := by
  rw [readRows, o.table.args.count, o.table.args.coeff, Int.toNat_natCast, Int.toNat_natCast]
  apply List.map_congr_left
  intro i hi
  exact funext (o.table.zs ⟨i, List.mem_range.mp hi⟩)

/-- List equality includes all multiplicities and the precise exploration order. -/
theorem Output.leaves (o : Output p w C b u) (target : Backsolve.Target C b A t) :
    readRows u n = (Tiny.explore A t (Tiny.table A) n (fun _ => 0)).leaves :=
  o.ordered.trans (Backsolve.enumeration target)

theorem Output.decode (o : Output p w C b u) (target : Backsolve.Target C b A t)
    (i : Fin (leafCount n)) :
    Edge.rowView u (base p n + i.val*n) n = MixedRadix.decode A t (Tiny.table A) i.val :=
  (funext (o.values i)).trans (Backsolve.leaf target i.isLt)

theorem contract (l : Layout W p n) (h : Input p C b s) (fit : Fits w C b)
    (wide : width n w ≤ (W.env 0).width) (target : Backsolve.Target C b A t) :
    Runs W text s (ticks n) (writes p n) (fun u =>
      Output p w C b u ∧ SameOutside (writes p n) s u ∧
      readRows u n = (Tiny.explore A t (Tiny.table A) n (fun _ => 0)).leaves) ∧
    PrefixIn text s (ticks n) (writes p n) ∧ Observed text s (accessLog p C b) := by
  obtain ⟨_, path, out⟩ := exact_run l h fit wide
  exact ⟨path.runs ⟨out, path.frame, out.leaves target⟩, path.writes, path.accesses⟩

#print axioms return_exact
#print axioms exact_run
#print axioms Output.ordered
#print axioms Output.leaves
#print axioms contract

end CVPRelease.TinyScan
