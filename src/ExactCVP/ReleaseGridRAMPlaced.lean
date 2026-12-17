import ExactCVP.ReleaseGridRAMWords

/-! # A single return tick, composable at any live caller PC -/

namespace CVPRelease.GridRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open Edge (ExactRun Observed Log)
open Grid (entryBits)

variable {W : Window} {P : Program} {x y z v : State} {s u : Memory}
  {m n g p d l k j : ℕ} {A : Basis m n} {log : Log}

/-- Position-independent data width. The time charge below also counts
the bits of the relocated branch targets. -/
def operandBits (hi b : ℕ) := b + DenomRAM.addrLen hi + 2

def tempBits (hi b : ℕ) := 2 * operandBits hi b + 1

def charge (hi limit b k : ℕ) :=
  let a := DenomRAM.addrLen (max hi limit)
  (1 + 3*a + (b+a+3)*(b+a+3)) * k

theorem charge_eq (W : Window) (limit k : ℕ) :
    W.unit limit * k = charge W.hi limit W.width k := by
  rw [charge, DenomRAM.addrLen_eq, Window.unit, price, pow_two]
  rfl

theorem operandBits_eq (room : 256 < W.hi) :
    operandBits W.hi W.width = (W.env 96).width := by
  simp only [operandBits, DenomRAM.addrLen_eq, Window.env, max_eq_left (by omega : 96 ≤ W.hi)]

/-- Witness chosen before any host program. It records both stages, and
retains the actual prefix length rather than substituting an upper bound. -/
structure Certificate (W : Window) (A : Basis m n) (p d : ℕ) (s u : Memory) (log : Log) : Prop where
  lay : Layout W m n (entryBits A) p d
  path : ExactRun W text s u log.length (writes d (count m n (entryBits A)))
  duration : log.length ≤ ticks m n (entryBits A)
  out : Result A p d u
  observe : Observed text s log
  order : log.filterMap id = schedule p d A
  stages : ∃ t v, t ≤ prepTicks m n (entryBits A) ∧
    log.length = t + fillTicks (last m n (entryBits A)) ∧
    ExactRun W prepare s v t prepWrites ∧ Header m n (entryBits A) v ∧
    ExactRun W fillText v u (fillTicks (last m n (entryBits A))) (fillWrites d (count m n (entryBits A)))

theorem certificate (lay : Layout W m n (entryBits A) p d)
    (args : Args m n p d s) (data : WordsAt s p (fields A)) :
    ∃ u log, Certificate W A p d s u log := by
  obtain ⟨v, trace, first, bound, head, seen, order⟩ :=
    prepare_traffic A lay.srcHigh lay.srcEnd lay.fit args data
  obtain ⟨⟨u, second, done⟩, obs⟩ := fill_exact lay.dstHigh lay.dstEnd lay.fit head
    ((first.frame 212 (by decide)).trans args.dest)
  let tail := fillLog m n (entryBits A) d
  have len : (trace ++ tail).length = trace.length + fillTicks (last m n (entryBits A)) := by
    rw [List.length_append, fillLog_length]
  have path := (first.enlarge Finset.subset_union_left).seq
    (second.enlarge Finset.subset_union_right)
  refine ⟨u, trace ++ tail, lay, by rw [len]; exact path,
    by rw [len]; exact Nat.add_le_add_right bound _, result_of_fill lay args data path.frame done,
    seen.seq first rfl obs, ?_, trace.length, v, bound, len, first, head, second⟩
  rw [List.filterMap_append, order, fill_stores]
  rfl

/-- The same final memory and tick count apply in every enclosing image. -/
theorem Certificate.runs (h : Certificate W A p d s u log) :
    Runs W text s (ticks m n (entryBits A)) (writes d (count m n (entryBits A))) (Result A p d) :=
  ⟨u, log.length, h.path.steps, h.duration, h.out, h.path.frame, h.path.writes⟩

structure Cut (P : Program) (x y z : State) (m n g d t : ℕ) : Prop where
  pc : y.pc = x.pc+76
  live : y.halted = false
  header : Header m n g y.mem
  first : run P t x = PMF.pure y
  second : run P (fillTicks (last m n g)) y = PMF.pure z
  pre : WritePrefix P x t prepWrites
  post : WritePrefix P y (fillTicks (last m n g)) (fillWrites d (count m n g))

theorem Cut.preserved {t : ℕ} (h : Cut P x y z m n g d t) (high : 257 < d)
    (le : j ≤ fillTicks (last m n g)) (hv : v ∈ (run P j y).support) :
    Header m n g v.mem := h.header.keep high (h.post.frame _ le v hv)

structure Placed (W : Window) (P : Program) (x z : State) (A : Basis m n)
    (p d : ℕ) (log : Log) : Prop where
  cert : Certificate W A p d x.mem z.mem log
  pc : z.pc = x.pc + 96
  live : z.halted = false
  span : ∀ limit, x.pc + 96 ≤ limit → Span W limit P x z log.length
  frame : WritePrefix P x log.length (writes d (count m n (entryBits A)))
  accesses : Chunks.Follows P x log
  operands : PrefixBounds P x log.length W.hi (operandBits W.hi W.width)
  temps : WriteBound P x log.length (tempBits W.hi W.width)
  split : ∃ t y, t ≤ prepTicks m n (entryBits A) ∧
    log.length = t + fillTicks (last m n (entryBits A)) ∧ Cut P x y z m n (entryBits A) d t

theorem Certificate.placed (h : Certificate W A p d x.mem u log)
    (live : x.halted = false) (here : At P x.pc (code x.pc)) :
    ∃ z, z.mem = u ∧ Placed W P x z A p d log := by
  obtain ⟨z, hz, pc, running, spans⟩ := h.path.steps x rfl
  have host := spans P live here
  have traffic := h.observe P x rfl live here
  have room : 256 < W.hi := by have := h.lay.srcHigh; have := h.lay.srcEnd; omega
  rw [text_size] at pc host
  refine ⟨z, hz, hz.symm ▸ h, pc, running live, host, h.path.writes P x rfl live here,
    traffic, ?_, ?_, ?_⟩
  · rw [operandBits_eq room]
    exact operand_bound h.path.steps live here
  · rw [tempBits, operandBits_eq room]
    exact write_bound h.path.steps live here traffic h.order h.lay.fit
  · obtain ⟨t, w, ht, len, first, head, second⟩ := h.stages
    obtain ⟨y, hy, yp, yl, yo⟩ := first.steps x rfl
    obtain ⟨b, _, _, _, bo⟩ := second.steps y hy
    have full : At P x.pc (fragment ctl (lowered (.seq prepare fillText)) x.pc) := here
    have rest : At P y.pc (fragment ctl (lowered fillText) y.pc) := yp ▸ full.second
    have left := (yo P live full.first _ le_rfl).run
    have right := (bo P (yl live) rest _ le_rfl).run
    have total := (host _ le_rfl).run
    rw [len, run_add, left, PMF.pure_bind, right] at total
    have bz : b = z := by
      have mem : b ∈ (PMF.pure z).support := by rw [← total]; simp
      exact (PMF.mem_support_pure_iff _ _).mp mem
    subst b
    exact ⟨t, y, ht, len, yp, yl live, hy.symm ▸ head, left, right,
      first.writes P x rfl live full.first, second.writes P y hy (yl live) rest⟩

namespace Placed
variable (h : Placed W P x z A p d log)
include h

theorem law : run P log.length x = PMF.pure z := (h.span _ le_rfl).run

theorem member : z ∈ (run P log.length x).support := by rw [h.law]; simp

theorem resume (fuel : ℕ) : run P (log.length+fuel) x = run P fuel z := by
  rw [run_add, h.law, PMF.pure_bind]

theorem time : z.time ≤ x.time + charge W.hi (x.pc+96) W.width (ticks m n (entryBits A)) := by
  rw [← charge_eq]
  exact (h.span _ le_rfl).time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h.cert.duration) _)

theorem prefix_at (le : j ≤ log.length) (hv : v ∈ (run P j x).support) :
    v.halted = false ∧ SameOutside (writes d (count m n (entryBits A))) x.mem v.mem ∧
    Args m n p d v.mem ∧ WordsAt v.mem p (fields A) ∧
    ∀ a, v.mem a = x.mem a ∨ bits (v.mem a) ≤ tempBits W.hi W.width := by
  have fr := h.frame.frame _ le v hv
  have ini := h.cert.path.frame
  have back : SameOutside (writes d (count m n (entryBits A))) z.mem v.mem :=
    fun a ha => (fr a ha).trans (ini a ha).symm
  exact ⟨live_prefix h.law h.live le hv, fr, h.cert.out.args.keep h.cert.lay.dstHigh back,
    h.cert.lay.keep h.cert.out.input back, h.temps.changed le hv⟩

end Placed

#print axioms charge
#print axioms tempBits
#print axioms certificate
#print axioms Certificate.placed
#print axioms Placed.prefix_at

end CVPRelease.GridRAM
