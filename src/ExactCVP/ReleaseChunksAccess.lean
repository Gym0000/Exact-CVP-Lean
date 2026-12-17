import ExactCVP.ReleaseChunksRun

/-! Ordered observations of the actual indirect instructions. The log has one
entry for every tick, including direct arithmetic and control transfers. -/

namespace CVPRelease.Chunks

open CVP.BlockSearch
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

/-- Effective address and word transferred by a load or store. -/
inductive Access where
  | read (addr : ℕ) (word : ℤ)
  | write (addr : ℕ) (word : ℤ)

/-- Observe the opcode fetched from the real program using the current memory. -/
def indirect (m : Memory) : Option Instr → Option Access
  | some (.load _ p) => some (.read (m p).toNat (m (m p).toNat))
  | some (.store p r) => some (.write (m p).toNat (m r))
  | _ => none

/-- Every supported state at each tick exhibits the prescribed access.
A `none` entry rules out both a load and a store. -/
def Follows (P : Program) (s : State) (log : List (Option Access)) : Prop :=
  ∀ j (hj : j < log.length), ∀ v ∈ (run P j s).support,
    indirect v.mem P[v.pc]? = log[j]

variable {P : Program} {s u : State} {w : Window} {m : Memory}
  {src dst N T : ℕ} {hN : 0 < N} {b : Fin (blocks N T)} {f : Fin N → ℤ}

namespace Follows

theorem single {a : Option Access} (h : indirect s.mem P[s.pc]? = a) :
    Follows P s [a] := by
  intro j hj v hv
  obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
  obtain rfl : v = s := (PMF.mem_support_pure_iff _ _).mp hv
  exact h

theorem append {l r : List (Option Access)} (first : Follows P s l)
    (path : run P l.length s = PMF.pure u) (second : Follows P u r) :
    Follows P s (l ++ r) := by
  intro j hj v hv
  rw [List.length_append] at hj
  by_cases early : j < l.length
  · rw [List.getElem_append_left early]
    exact first j early v hv
  · have h : l.length ≤ j := by omega
    rw [List.getElem_append_right h]
    rw [← Nat.add_sub_of_le h, run_add, path, PMF.pure_bind] at hv
    exact second _ (by omega) v hv

theorem jump {reg target : ℕ} (atPC : P[s.pc]? = some (.jmpPos reg target)) :
    Follows P s [none] := single (by rw [atPC]; rfl)

theorem transfer {target : ℕ} (live : s.halted = false)
    (placed : At P s.pc [.const ctl 1, .jmpPos ctl target]) :
    Follows P s [none, none] := by
  have a : P[s.pc]? = some (.const ctl 1) := by simpa using placed 0 (by simp)
  have j : P[(constState s ctl 1).pc]? = some (.jmpPos ctl target) := by
    change P[s.pc + 1]? = _
    simpa using placed 1 (by simp)
  have path : run P 1 s = PMF.pure (constState s ctl 1) := by
    rw [run_one, step_const P s ctl 1 live a]
  exact (single (a := none) (P := P) (s := s) (by rw [a]; rfl)).append path (jump j)

end Follows

/-- A proof-side list of observations for a straight-line block. -/
noncomputable def blockLog : Ops → Memory → List (Option Access)
  | [], _ => []
  | op :: ops, m =>
      let o := op.lower bank 0
      indirect m (some o.instruction) :: blockLog ops (o.eval m false)

theorem follows_block (ops : Ops)
    (det : ∀ op ∈ ops, ∀ d, op.lower bank 0 ≠ .fairBit d)
    (live : s.halted = false) (placed : At P s.pc (fragment ctl (lowered (block ops)) s.pc)) :
    Follows P s (blockLog ops s.mem) := by
  induction ops generalizing s with
  | nil => intro j hj; exact False.elim (Nat.not_lt_zero _ hj)
  | cons op ops ih =>
    let o := op.lower bank 0
    let c := Deterministic.atom ctl o (det op List.mem_cons_self)
    have atOp : At P s.pc (fragment ctl (.atom o) s.pc) := placed.first
    have fetch : P[s.pc]? = some o.instruction := by
      simpa [fragment, locations, Event.instruction] using atOp 0 (by simp [fragment, locations])
    have first : Follows P s [indirect s.mem (some o.instruction)] := by
      exact Follows.single (by rw [fetch])
    have tail : At P (c.result s).pc (fragment ctl (lowered (block ops)) (c.result s).pc) :=
      placed.second
    exact first.append (c.correct P s live atOp)
      (ih (fun x h => det x (List.mem_cons_of_mem _ h)) (c.result_running s live) tail)

/-- The eleven ticks of iteration `i`. The sole load uses the upstream clamp.
The next tick stores the same payload at the unpadded output offset. -/
def roundLog (src dst : ℕ) (hN : 0 < N) (b : Fin (blocks N T)) (f : Fin N → ℤ)
    (i : Fin T) : List (Option Access) :=
  [none, none, some (.read (src + (address hN b i).val) (chunk hN f b i)),
    some (.write (dst + i.val) (chunk hN f b i)), none, none, none, none, none, none, none]

/-- All indirect accesses in program order, including the initial and final
ticks that perform no indirect access. -/
def copyLog (src dst : ℕ) (hN : 0 < N) (b : Fin (blocks N T)) (f : Fin N → ℤ) :=
  [none, none, none, none] ++
    ((List.finRange T).flatMap (roundLog src dst hN b f) ++ [none, none, none])

theorem copyLog_length (src dst : ℕ) (hN : 0 < N) (b : Fin (blocks N T)) (f : Fin N → ℤ) :
    (copyLog src dst hN b f).length = copyTicks T := by
  have rounds (l : List (Fin T)) :
      (l.flatMap (roundLog src dst hN b f)).length = l.length * 11 := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      change 11 + _ = _
      omega
  simp only [copyLog, List.length_append, rounds, List.length_finRange, List.length_cons,
    List.length_nil, copyTicks]

theorem follows_body (lay : Layout w src dst N T) (table : TableAt m src f)
    (args : Args m src dst N T b.val) (i : Fin T) {left : ℕ}
    (regs : Live m left (cursor b i.val) (dst + i.val))
    (wide : FitsChunk w hN b f) (hm : s.mem = m) (live : s.halted = false)
    (placed : At P s.pc (fragment ctl (lowered copyBody) s.pc)) :
    Follows P s [none, some (.read (src + (address hN b i).val) (chunk hN f b i)),
      some (.write (dst + i.val) (chunk hN f b i)), none, none, none, none, none] := by
  have read : m (src + cursor b i.val) = chunk hN f b i := table (address hN b i)
  have si := cursor_lt hN b i.val
  have sn := lay.srcEnd
  have dt := lay.dstEnd
  obtain ⟨v, fetch, _⟩ := fetch_exact lay.room (by omega) (by omega)
    (lay.srcFree _ si) (lay.dstFree _ i.isLt) args.source regs read (wide i)
  obtain ⟨z, _, pc, running, span⟩ := fetch.steps s hm
  have first := follows_block fetchOps
    (by simp [fetchOps, Named.Op.lower]) live placed.first
  have free := lay.srcFree _ si
  rw [mem_reserved] at free
  have ne : src + cursor b i.val ≠ 24 := by omega
  have eff : ((src : ℤ) + cursor b i.val).toNat = src + cursor b i.val := by omega
  simp [fetchOps, blockLog, Named.Op.lower, Op.instruction, Op.eval, indirect, hm,
    Finsupp.update_apply, args.source, regs.offset, regs.pointer, eff, ne, read] at first
  have tail := follows_block advanceOps
    (by simp [advanceOps, Named.Op.lower]) (running live) (P := P) (pc ▸ placed.second)
  simp [advanceOps, blockLog, Named.Op.lower, Op.instruction, indirect] at tail
  exact first.append (span P live placed.first _ le_rfl).run tail


theorem follows_loop (lay : Layout w src dst N T) (wide : FitsChunk w hN b f)
    {n : ℕ} (bound : n ≤ T) (inv : Streaming src dst hN b f n s.mem)
    (live : s.halted = false)
    (placed : At P s.pc (fragment ctl (lowered (.whilePos 21 copyBody)) s.pc)) :
    Follows P s (((List.finRange T).drop (T - n)).flatMap (roundLog src dst hN b f) ++
      [none, none, none]) := by
  induction n generalizing s with
  | zero =>
    have atLoop : At P s.pc (fragment ctl (.whilePos 21 (lowered copyBody)) s.pc) := placed
    obtain ⟨head, exitAt, _, _⟩ := atLoop.whileParts
    let x := testState 21 (s.pc + 3) s
    have off : ¬0 < s.mem 21 := by rw [inv.live.remaining]; simp
    have pc : x.pc = s.pc + 1 := by simp [x, testState_pc, off]
    have last := Follows.transfer (P := P) (s := x) (target := s.pc + (lowered copyBody).size + 5)
      rfl (pc.symm ▸ exitAt)
    rw [Nat.sub_zero, List.drop_of_length_le (by simp), List.flatMap_nil, List.nil_append]
    exact (Follows.jump head).append (test_run live head) last
  | succ j ih =>
    have atLoop : At P s.pc (fragment ctl (.whilePos 21 (lowered copyBody)) s.pc) := placed
    obtain ⟨head, _, bodyAt, backAt⟩ := atLoop.whileParts
    let x := testState 21 (s.pc + 3) s
    have on : 0 < s.mem 21 := by rw [inv.live.remaining]; omega
    have pc : x.pc = s.pc + 3 := by simp [x, testState_pc, on]
    have atBody : At P x.pc (fragment ctl (lowered copyBody) x.pc) := pc.symm ▸ bodyAt
    let i : Fin T := ⟨T - (j+1), by omega⟩
    have middle := follows_body lay inv.source inv.args i inv.live wide (s := x) rfl rfl atBody
    obtain ⟨v, path, next⟩ := inv.round lay wide (by omega)
    obtain ⟨y, mem, ypc, running, spans⟩ := path.steps x rfl
    have backCode : At P y.pc [.const ctl 1, .jmpPos ctl s.pc] := by
      rw [ypc, pc]
      exact backAt
    let z := transfer ctl s.pc y
    have zmem : z.mem = v.update ctl 1 := by rw [transfer_mem, mem]
    have zpc : z.pc = s.pc := transfer_pc ..
    have later := ih (s := z) (by omega) (zmem.symm ▸ next.control lay) rfl (zpc.symm ▸ placed)
    have tail := (Follows.transfer (running rfl) backCode).append
      (run_transfer P ctl s.pc y (running rfl) backCode) later
    have body := middle.append (spans P rfl atBody _ le_rfl).run tail
    have slots : (List.finRange T).drop (T - (j+1)) =
        i :: (List.finRange T).drop (T - j) := by
      rw [List.drop_eq_getElem_cons (by simp; omega), show T - (j+1) + 1 = T - j by omega]
      simp [i]
    rw [slots, List.flatMap_cons, List.append_assoc]
    exact (Follows.jump head).append (test_run live head) body

/-- Exact indirect-access schedule at any location. No execution can scan
an earlier block or read an old destination word. The schedule has one load
and one store per output slot, including each repeated padding word. -/
theorem copy_accesses (hN : 0 < N) (hT : 0 < T) (b : Fin (blocks N T))
    (lay : Layout w src dst N T) (args : Args m src dst N T b.val)
    (table : TableAt m src f) (wide : FitsChunk w hN b f)
    (hm : s.mem = m) (live : s.halted = false)
    (placed : At P s.pc (fragment ctl (lowered copyText) s.pc)) :
    Follows P s (copyLog src dst hN b f) := by
  obtain ⟨v, init, start⟩ := start_stream hN hT b lay args table
  obtain ⟨z, mem, pc, running, spans⟩ := init.steps s hm
  have first := follows_block initOps (by simp [initOps, Named.Op.lower]) live placed.first
  simp [initOps, blockLog, Named.Op.lower, Op.instruction, indirect] at first
  have loop := follows_loop lay wide le_rfl (s := z) (mem.symm ▸ start) (running live)
    (P := P) (pc ▸ placed.second)
  rw [Nat.sub_self, List.drop_zero] at loop
  exact first.append (spans P live placed.first _ le_rfl).run loop

end CVPRelease.Chunks
