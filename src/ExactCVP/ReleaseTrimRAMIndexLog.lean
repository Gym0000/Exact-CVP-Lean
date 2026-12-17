import ExactCVP.ReleaseTrimRAMMinLog

/-! Exact interleaving of the second score pass with stable ID stores. -/
namespace CVPRelease.TrimRAM
open LinftySVP.Algorithm.Structured (SameOutside Op)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun)
open Split (IntTable)
open LinftySVP.Algorithm (Memory bits addressBits Program State run bits_add_bound bits_mul_bound bits_sub_bound)
open Edge (Observed Log loopLog loopLog_length)
open Chunks (Access Follows indirect blockLog)
open LinftySVP.Algorithm.Structured (At fragment)
open RSA.Machine.Primitives

variable {W : Window} {s y : Memory} {c : Params} {u w k : ℕ} {f : Fin u → ℤ}

def idEvent (c : Params) (f : Fin u → ℤ) (i : Fin u) : Option Access :=
  if accept c f i then some (.write (c.ids+(seen c f i.val).length) (i.val : ℤ)) else none

def roundLog (c : Params) (f : Fin u → ℤ) (i : Fin u) : Log :=
  [none, none, some (.read (c.scores+i.val) (f i)), none, none, none, none, none, none,
    none, idEvent c f i, none]

def scanLog (c : Params) (f : Fin u → ℤ) : Log :=
  [none,none,none,none] ++ loopLog (fun i => roundLog c f i.rev) u le_rfl

def indexLog (c : Params) (f : Fin u → ℤ) : Log :=
  minimumLog c f ++ (List.replicate (powerTicks c) none ++
    (scanLog c f ++ List.replicate (cutTicks c (survivors c f).length) none))

theorem scanLog_length (c : Params) (f : Fin u → ℤ) : (scanLog c f).length = scanTicks u := by
  rw [scanLog, List.length_append, loopLog_length (ticks := 12) (fun _ => rfl)]
  rfl

theorem indexLog_length (c : Params) (f : Fin u → ℤ) : (indexLog c f).length = filterTicks c f := by
  simp only [indexLog, List.length_append, List.length_replicate, minimumLog_length, scanLog_length]
  rfl

theorem emit_accesses (W : Window) {i : Fin u} (h : Read c f k i s) :
    Observed emitText s [none, idEvent c f i, none] := by
  have test : 0 < s 44 ↔ accept c f i = true := by
    rw [h.slack, accept, decide_eq_true_eq]
    omega
  unfold idEvent
  split
  next yes =>
    have body : Observed (block emitOps) s
        [some (.write (c.ids+(seen c f i.val).length) (i.val : ℤ)), none] := by
      apply Observed.ops _ (by simp [emitOps, lower])
      have addr : (s 45).toNat = c.ids+(seen c f i.val).length := by rw [h.slot]; omega
      simp [emitOps, blockLog, lower, Op.instruction, indirect, addr, h.id]
    exact observe_on (r := r[44]) (test.mpr yes) body
  next no =>
    exact observe_off (r := r[44]) (mt test.mp no) (skip_exact W s scanRegs) (observe_skip _) rfl

theorem round_accesses (l : Layout W c u w) (fit : Bounds c f w) (i : Fin u)
    (h : Scanning c f (i.val+1) s) : Observed scanBody s (roundLog c f i.rev) := by
  have idx : i.rev.val + (i.val+1) = u := by simp only [Fin.rev]; omega
  obtain ⟨m, path, d⟩ := read_exact l fit h i.rev idx
  have rd : Observed (block readOps) s
      [none, none, some (.read (c.scores+i.rev.val) (f i.rev)), none, none, none, none, none, none] := by
    apply Observed.ops _ (by simp [readOps, lower])
    have hi := l.scoreHigh
    have r := (Cursor.ready h).input.resident
    generalize i.rev = j at idx ⊢
    have index : (u : ℤ) - (i.val+1 : ℤ) = (j.val : ℤ) := by omega
    have eff : ((c.scores : ℤ)+j.val).toNat = c.scores+j.val := by omega
    have ne43 : c.scores+j.val ≠ 43 := by omega
    have ne44 : c.scores+j.val ≠ 44 := by omega
    simp [readOps, blockLog, lower, Op.instruction, Op.eval, indirect, Finsupp.update_apply,
      r.count, Cursor.rem h, index, r.base, eff, ne43, ne44, r.data j]
  exact rd.seq path rfl (emit_accesses W d)

theorem scan_accesses (l : Layout W c u w) (fit : Bounds c f w) (h : Ready c f s) :
    Observed scanText s (scanLog c f) := by
  obtain ⟨a, init, start⟩ := start_exact l h fit
  have first : Observed (block startOps) s [none,none,none,none] :=
    Observed.ops _ (by simp [startOps, lower]) rfl
  exact first.seq init rfl (Observed.countdown (reg := r[40]) (I := Scanning c f)
    (ticks := 12) (f := fun i : Fin u => roundLog c f i.rev) (fun _ => rfl)
    (fun _ _ inv => Cursor.rem inv) (fun _ _ inv => Cursor.control inv l)
    (fun _ _ lt inv => scan_step l fit lt inv)
    (fun i _ inv => round_accesses l fit i inv) start)

theorem index_accesses (l : Layout W c u w) (h : Input c f s) (fit : Bounds c f w) :
    Observed indexText s (indexLog c f) := by
  obtain ⟨m, a, low, power, ready⟩ := prepare_exact l h fit
  obtain ⟨b, scan, filled, _⟩ := scan_exact l fit ready
  exact (minimum_accesses l h fit).seq low (minimumLog_length ..)
    ((power_accesses l (h.keep l low.frame)).seq power (List.length_replicate ..)
      ((scan_accesses l fit ready).seq scan (scanLog_length ..) (cut_accesses l filled)))

#print axioms index_accesses
end CVPRelease.TrimRAM
