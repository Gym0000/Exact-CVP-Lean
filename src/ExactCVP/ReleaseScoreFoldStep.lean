import ExactCVP.ReleaseScoreFoldStreamCode

/-! # Descriptor fetch, physical handoff and cursor arithmetic -/

namespace CVPRelease.ScoreFold

open LinftySVP.Algorithm (Memory Program State bits run)
open LinftySVP.Algorithm.Structured (At fragment SameOutside testState testState_pc Op
  transfer transfer_mem transfer_pc run_transfer)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log rowView)
open ScoreRAM
open Spec (Basis Coeff)
open CVPBase.Distance (key squared denominator)

open LinftySVP.Algorithm (bits_sub_bound addressBits)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open RSA.Machine.Primitives

open Chunks (blockLog indirect)

variable {m n w p q H L : ℕ} {W : Window} {s u y : Memory}
  {B : Basis m n} {t : Fin m → ℚ} {a c : Reply n} {x z : Row n}
variable {d k : ℕ} {xs : List (Reply n)}

def fetchWrites : Finset ℕ := {214,215,222,256}

theorem fetch_sub : fetchWrites ⊆ clientWrites := by
  intro i hi
  simp only [fetchWrites, Finset.mem_insert, Finset.mem_singleton] at hi
  rw [mem_clientWrites, mem_updateWrites]
  omega

theorem flag_bits (room : 256 < W.hi) (c : Reply n) : bits (flag c) ≤ (W.env 0).width := by
  cases c with
  | none => exact Nat.zero_le _
  | some _ => exact one_fits room

theorem flag_exact (high : 258 ≤ d) (finish : d+2 ≤ W.hi) (tag : s d = flag c)
    (cur : Cursor d k s) :
    ∃ y, Traced W (block flagOps) s y 2 fetchWrites [some (.read d (flag c)),none] ∧
      y 215 = flag c ∧ Cursor (d+1) k y := by
  have room : 256 < W.hi := by omega
  have wd : addressBits d ≤ (W.env 0).width := address_word (i := d) (by omega)
  have one := one_fits room
  have bound := flag_bits room c
  have safe : safeBlock W flagOps s := by
    simp [flagOps, safeBlock, safeOp, lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, cur.addr, cur.one, wd, one, tag, bound]
    omega
  have writes : writesIn fetchWrites flagOps s := by
    simp [flagOps, writesIn, lower, Op.writeAddress, fetchWrites]
  have path := ExactRun.ofBlock flagOps safe writes
  refine ⟨_, ⟨path, rfl, ?_⟩, ?_, ?_⟩
  · apply Observed.ops _ (by simp [flagOps, lower])
    simp [flagOps, blockLog, lower, Op.instruction, indirect, cur.addr, tag]
  · simp [flagOps, evalBlock, lower, Op.eval, Finsupp.update_apply, cur.addr, tag]
  · constructor <;>
      simp [flagOps, evalBlock, lower, Op.eval, Finsupp.update_apply, cur.addr, cur.count, cur.one]

theorem pointer_exact {r : ℕ} (high : 258 ≤ d) (finish : d < W.hi)
    (addr : s 222 = (d : ℤ)) (ptr : s d = (r : ℤ)) (endRow : r ≤ W.hi) :
    Traced W (block pointerOps) s (s.update 214 (r : ℤ)) 1 fetchWrites [some (.read d r)] := by
  have wd : addressBits d ≤ (W.env 0).width := address_word finish.le
  have wr : addressBits r ≤ (W.env 0).width := address_word endRow
  have safe : safeBlock W pointerOps s := by
    simp [pointerOps, safeBlock, safeOp, lower, Op.instruction, operands, memoryAddresses,
      addr, ptr, wd, wr]
    omega
  have writes : writesIn fetchWrites pointerOps s := by
    simp [pointerOps, writesIn, lower, Op.writeAddress, fetchWrites]
  have path := ExactRun.ofBlock pointerOps safe writes
  have eq : evalBlock pointerOps s = s.update 214 (r : ℤ) := by
    simp [pointerOps, evalBlock, lower, Op.eval, addr, ptr]
  rw [eq] at path
  refine ⟨path, rfl, ?_⟩
  apply Observed.ops _ (by simp [pointerOps, lower])
  simp [pointerOps, blockLog, lower, Op.instruction, indirect, addr, ptr]

theorem fetch_exact (high : 258 ≤ d) (finish : d+2 ≤ W.hi) (slot : Slot W w s d c)
    (cur : Cursor d k s) :
    ∃ y, Traced W fetchText s y (fetchTicks c) fetchWrites (fetchLog d c) ∧
      Candidate W w c y ∧ Cursor (d+1) k y := by
  have room : 256 < W.hi := by omega
  obtain ⟨u, load, tag, now⟩ := flag_exact high finish slot.tag cur
  have bound : bits (u 215) ≤ (W.env 0).width := tag ▸ flag_bits room c
  cases c with
  | none =>
    have zero : u 215 = 0 := tag
    have test := trace_no (r := ⟨215, by decide⟩) (a := block pointerOps)
      (by change ¬0 < u 215; omega) room bound (by decide : ctl ∈ fetchWrites) (trace_skip ..)
    exact ⟨_, load.seq test, Candidate.empty (by
      simp [show ctl = 256 from rfl, Finsupp.update_apply, zero]), now.control⟩
  | some z =>
    have one : u 215 = 1 := tag
    obtain ⟨ptr, loc, fit⟩ := slot.payload z rfl
    have here := (high_frame (load.frame.mono fetch_sub) (d+1) (by omega)).trans ptr
    have get := pointer_exact (d := d+1) (by omega) (by omega) now.addr here
      ((Nat.le_add_right ..).trans loc.finish)
    have test := trace_yes (r := ⟨215, by decide⟩) (b := .skip)
      (by change 0 < u 215; omega) room bound get
    have path := load.seq test
    refine ⟨_, path, Candidate.present ?_ ?_ (loc.keep (path.frame.mono fetch_sub)) fit, ?_⟩
    · simp [Finsupp.update_apply, one]
    · simp
    · constructor <;> simp [Finsupp.update_apply, now.addr, now.count, now.one]

theorem init_exact (room : 256 < W.hi) (count : s 221 = (k : ℤ)) (addr : s 222 = (d : ℤ)) :
    ∃ y, Traced W (block initOps) s y 2 clientWrites [none,none] ∧
      y 216 = 0 ∧ Cursor d k y := by
  have zero : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have one := one_fits room
  have safe : safeBlock W initOps s := by
    simp [initOps, safeBlock, safeOp, lower, Op.instruction, operands, memoryAddresses, one, zero]
    omega
  have writes : writesIn clientWrites initOps s := by
    simp [initOps, writesIn, lower, Op.writeAddress, mem_clientWrites, mem_updateWrites]
  have path := ExactRun.ofBlock initOps safe writes
  refine ⟨_, ⟨path, rfl, Observed.ops _ (by simp [initOps, lower]) rfl⟩, ?_, ?_⟩
  · simp [initOps, evalBlock, lower, Op.eval, Finsupp.update_apply]
  · constructor <;> simp [initOps, evalBlock, lower, Op.eval, Finsupp.update_apply, count, addr]

theorem next_exact (room : 256 < W.hi) (finish : d+2 ≤ W.hi) (bound : k+1 ≤ W.hi)
    (cur : Cursor (d+1) (k+1) s) :
    ∃ y, Traced W (block nextOps) s y 2 {221,222} [none,none] ∧ Cursor (d+2) k y := by
  have wd : bits ((d : ℤ) + 1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have wk : bits ((k : ℤ) + 1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word bound
  have one := one_fits room
  have safe : safeBlock W nextOps s := by
    simp [nextOps, safeBlock, safeOp, lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, cur.addr, cur.count, cur.one, one, wd, wk]
    omega
  have writes : writesIn {221,222} nextOps s := by
    simp [nextOps, writesIn, lower, Op.writeAddress]
  have path := ExactRun.ofBlock nextOps safe writes
  refine ⟨_, ⟨path, rfl, Observed.ops _ (by simp [nextOps, lower]) rfl⟩, ?_⟩
  constructor <;> simp [nextOps, evalBlock, lower, Op.eval, Finsupp.update_apply,
    cur.addr, cur.count, cur.one, add_assoc]

/-- One physical iteration, with the incumbent at entry and exit and no
assumption on the previous contents of the argument or scratch registers. -/
theorem step_exact (h : Inputs W p q w B t s) (old : Winner W w B t a s)
    (ds : StreamAt W w s d (c :: xs)) (cur : Cursor d (xs.length+1) s)
    (wide : scoreWidth w m n + 1 ≤ (W.env 0).width) :
    ∃ y, Traced W stepText s y (stepTicks m a c) clientWrites (stepLog p q d B t a c) ∧
      Winner W w B t (advance B t a c) y ∧ Cursor (d+2) xs.length y := by
  obtain ⟨u, load, cand, mid⟩ := fetch_exact ds.high ds.space ds.head cur
  have start := load.enlarge fetch_sub
  have prior := old.keep start.frame (load.frame 216 (by decide))
    (load.frame 217 (by decide)) (load.frame 218 (by decide))
  obtain ⟨v, call, win⟩ := update_exact (h.keep start.frame) prior cand wide
  have bound := ds.finish
  rw [List.length_cons] at bound
  obtain ⟨y, bump, done⟩ := next_exact h.room ds.space (by omega) (mid.keep call.frame)
  have last := bump.enlarge (show ({221,222} : Finset ℕ) ⊆ clientWrites by decide)
  exact ⟨y, start.seq ((call.enlarge sub_client).seq last),
    win.keep last.frame (bump.frame 216 (by decide)) (bump.frame 217 (by decide))
      (bump.frame 218 (by decide)), done⟩

#print axioms fetch_sub
#print axioms flag_bits
#print axioms flag_exact
#print axioms pointer_exact
#print axioms fetch_exact
#print axioms init_exact
#print axioms next_exact
#print axioms step_exact

end CVPRelease.ScoreFold
