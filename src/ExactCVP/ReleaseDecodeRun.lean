import ExactCVP.ReleaseDecodePrice
import ExactCVP.ReleaseDecodeValue

/-!
# From the gate's return registers to a checked integer array

No initialization of the low scratch words, the compiler control cell,
or the destination interval is required. The final write set depends on
the number of completed fields, including on rejected paths.
-/

namespace CVPRelease.Decode

open LinftySVP.Algorithm (Program State Memory run run_add addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib (PrefixIn)
open RSA.RAM.Lib.Compose
open CVPBase.Encoding
open CVPBase.IntegerStream (Slice)
open Parse.Dynamic (domain mem_domain)

/-- These conditions are established by the linked call. The tag premise
applies only on a positive gate decision. -/
structure Source (F out d n cap : ℕ) (g m : Memory) : Prop where
  low : 257 ≤ out
  sep : out + 1 + cap ≤ d
  room : d + cap ≤ F
  pos : 0 < n
  fit : n ≤ cap
  expected : m 12 = ↑n
  dst : m 13 = ↑d
  bit : Tags.IsBit (m 225)
  gate : m 225 = 1 ↔ marked cap g = true
  ptr : m 226 = ↑(out+2 : ℕ)
  signed : ∃ c ≤ cap, m 227 = (c : ℤ) - 1
  ready : marked cap g = true → Tags.Ready out m (stream cap g)

variable {F out d n cap k j b : ℕ} {g m : Memory} {s t u v : State} {P : Program}
  {fs : List Signed} {tail : List Bool}

theorem Source.short (h : Source F out d n cap g m) : (stream cap g).length < cap :=
  stream_short (h.pos.trans_le h.fit) _

theorem Source.layout (h : Source F out d n cap g m) :
    Parse.Dynamic.Layout d (out+2) (stream cap g).length F := by
  have := h.low
  have := h.sep
  have := h.room
  have := h.short
  exact ⟨by omega, by omega, by omega, by omega, Or.inr (by omega)⟩

theorem Source.block (h : Source F out d n cap g m) :
    Parse.Block (Parse.window F 0) setupOps m {0, 1, 2, 7} := by
  obtain ⟨c, hc, len⟩ := h.signed
  have := h.low
  have := h.sep
  have := h.room
  have := h.short
  exact setup_block (by omega) (by omega) (by omega) (by omega) h.bit h.ptr len h.dst

theorem Source.guarded (h : Source F out d n cap g m) :
    m 225 * m 227 = ↑(stream cap g).length ∧ Slice m (out+2) (stream cap g) := by
  rcases h.bit with no | yes
  · have bad : marked cap g ≠ true := fun ok => zero_ne_one (no.symm.trans (h.gate.mpr ok))
    rw [no, zero_mul, stream, ite_eq_right bad]
    exact ⟨rfl, by intro i hi; simp at hi⟩
  · have good := h.ready (h.gate.mp yes)
    rw [yes, one_mul, good.len]
    exact ⟨rfl, fun i hi => good.tags ⟨i, hi⟩⟩

theorem Source.prepared (h : Source F out d n cap g s.mem)
    (init : Parse.Visit (Parse.window F 0) setupOps {0, 1, 2, 7} P s u) :
    u.mem 1 = ↑(out+2 : ℕ) ∧ u.mem 0 = ↑(stream cap g).length ∧ u.mem 7 = ↑d ∧
    Slice u.mem (out+2) (stream cap g) := by
  have values := setup_values s.mem
  rw [← init.mem] at values
  have := h.low
  exact ⟨values.2.1.trans h.ptr, values.1.trans h.guarded.1, values.2.2.trans h.dst,
    fun i hi => (init.frame _ (by simp; omega)).trans (h.guarded.2 i hi)⟩

/-- Midpoints are states of the very same host, retaining the exact
parser duration, register values, and structured certificates. -/
structure Stages (P : Program) (F out d n cap : ℕ) (g : Memory)
    (s u v t : State) (fs : List Signed) (tail : List Bool) (k : ℕ) : Prop where
  init : Parse.Visit (Parse.window F 0) setupOps {0, 1, 2, 7} P s u
  parse : Parse.Dynamic.Returned P u d (out+2) F (stream cap g) fs tail k v
  check : Parse.Visit (Parse.rankWindow cap n) Parse.rankOps {2, 3} P v t

/-- The suffix has one complete structured certificate and a physical
law on the host starting at its actual entry state. -/
structure Returned (P : Program) (F out d n cap : ℕ) (g : Memory)
    (s t : State) (fs : List Signed) (tail : List Bool) (j : ℕ) : Prop where
  source : Source F out d n cap g s.mem
  placed : At P s.pc (image s.pc)
  start : s.halted = false
  stages : ∃ u v k, Stages P F out d n cap g s u v t fs tail k ∧ j = 4 + (k + 5)
  steps : Steps (window F cap) text s.mem t.mem j
  pre : PrefixIn text s.mem j (domain d fs.length)
  writes : WritePrefix P s j (domain d fs.length)
  frame : SameOutside (domain d fs.length) s.mem t.mem
  law : run P j s = PMF.pure t
  live : t.halted = false
  pc : t.pc = s.pc + 45
  duration : j ≤ fuel cap
  result : Result n cap out d g fs tail t.mem

theorem Returned.runs (r : Returned P F out d n cap g s t fs tail j) :
    Runs (window F cap) text s.mem (fuel cap) (domain d fs.length)
      (Result n cap out d g fs tail) :=
  ⟨t.mem, j, r.steps, r.duration, r.result, r.frame, r.pre⟩

theorem Returned.time (r : Returned P F out d n cap g s t fs tail j) (pc : s.pc = b+22) :
    t.time ≤ s.time + overhead F cap + addressBits b * fuel cap := by
  have := r.source.low
  have := r.source.sep
  have := r.source.room
  exact charge (by omega) pc r.placed r.start r.steps r.law r.duration

private theorem keep_result (parsed : Parse.Dynamic.Result d (out+2) (stream cap g) fs tail v.mem)
    (lo : 257 ≤ d) (src : 257 ≤ out) (fr : SameOutside {2, 3} v.mem t.mem) :
    Parse.Dynamic.Result d (out+2) (stream cap g) fs tail t.mem := by
  refine ⟨parsed.split, ?_, (fr _ (by simp)).trans parsed.remaining,
    (fr _ (by simp)).trans parsed.endPos, (fr _ (by simp)).trans parsed.next,
    (fr _ (by simp)).trans parsed.flag, (fr _ (by simp)).trans parsed.count,
    fun i => (fr _ (by simp; omega)).trans (parsed.table i)⟩
  intro i hi
  exact (fr _ (by simp; omega)).trans (parsed.source i hi)

private theorem init_subset (d k : ℕ) : ({0, 1, 2, 7} : Finset ℕ) ⊆ domain d k := by
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rw [mem_domain]
  omega

private theorem check_subset (d k : ℕ) : ({2, 3} : Finset ℕ) ⊆ domain d k := by
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rw [mem_domain]
  omega

private theorem assemble (src : Source F out d n cap g s.mem)
    (pl : At P s.pc (image s.pc)) (live : s.halted = false)
    (st : Stages P F out d n cap g s u v t fs tail k)
    (block : Parse.Block (Parse.rankWindow cap n) Parse.rankOps v.mem {2, 3})
    (value : t.mem 2 = if tail = [] ∧ fs.length = n then 1 else 0) :
    Returned P F out d n cap g s t fs tail (4 + (k + 5)) := by
  have low := src.layout.dst
  have room := src.room
  have fit := src.fit
  have short := src.short
  have beginSteps : Steps (window F cap) setup s.mem u.mem 4 := by
    rw [st.init.mem]
    exact widen src.block.steps le_rfl (Nat.zero_le _)
  have parseSteps : Steps (window F cap) Parse.Dynamic.text u.mem v.mem k :=
    widen st.parse.steps le_rfl (short.le.trans (Nat.le_add_right ..))
  have testSteps : Steps (window F cap) Parse.rankText v.mem t.mem 5 := by
    rw [st.check.mem]
    exact widen block.steps (show 30 ≤ F by omega) (rank_width (by omega) (by omega))
  have pre : PrefixIn text s.mem (4 + (k + 5)) (domain d fs.length) := by
    refine prefixIn_mono (prefixIn_seq beginSteps st.init.pre
      (prefixIn_seq parseSteps st.parse.pre st.check.pre)) ?_
    exact Finset.union_subset (init_subset ..)
      (Finset.union_subset (Finset.Subset.refl _) (check_subset ..))
  have law : run P (4 + (k + 5)) s = PMF.pure t := by
    rw [run_add, show run P 4 s = PMF.pure u from st.init.span.run, PMF.pure_bind,
      st.parse.resume]
    exact st.check.span.run
  have writes := pre P s rfl live pl
  have fr := writes.frame _ le_rfl t (by rw [law]; simp)
  have up : u.pc = s.pc + 4 := st.init.pc
  have vp := st.parse.pc
  have tp : t.pc = v.pc + 5 := st.check.pc
  have time := st.parse.duration
  have gate : t.mem 225 = s.mem 225 := fr _ (by rw [mem_domain]; omega)
  refine ⟨src, pl, live, ⟨u, v, k, st, rfl⟩, beginSteps.seq (parseSteps.seq testSteps),
    pre, writes, fr, law, st.check.live, by omega, by unfold fuel; omega, ?_⟩
  exact ⟨keep_result st.parse.result low src.low st.check.frame, src.pos,
    (fr _ (by rw [mem_domain]; omega)).trans src.expected,
    (fr _ (by rw [mem_domain]; omega)).trans src.dst, by rw [gate]; exact src.gate, value⟩

/-- Run on every gate return, taking the unique framing from the bits. -/
theorem placed_run (pl : At P s.pc (image s.pc)) (live : s.halted = false)
    (src : Source F out d n cap g s.mem) :
    ∃ fs tail j t, Returned P F out d n cap g s t fs tail j := by
  obtain ⟨first, middle, last⟩ := image_parts pl
  obtain ⟨u, init⟩ := src.block.visit live first
  have up : u.pc = s.pc + 4 := init.pc
  obtain ⟨ptr, len, dst, tags⟩ := src.prepared init
  obtain ⟨fs, tail, fr⟩ := Parse.split_exists (stream cap g)
  obtain ⟨k, v, hosts⟩ := Parse.Dynamic.uniform init.live src.layout ptr len dst tags fr
  have parsed := hosts P (by rw [up]; exact middle)
  have low := src.layout.dst
  have rank := (parsed.frame 12 (by rw [mem_domain]; omega)).trans
    ((init.frame _ (by simp)).trans src.expected)
  have flag : v.mem 9 = 0 ∨ v.mem 9 = 1 := by rw [parsed.result.flag]; split <;> simp
  have fit : fs.length ≤ cap := by have := fr.count; have := src.short; omega
  have test := Parse.rank_block parsed.result.count rank flag fit
  obtain ⟨t, hit⟩ := test.visit (P := P) parsed.live (by rw [parsed.pc, up]; exact last)
  refine ⟨fs, tail, _, t, assemble src pl live ⟨init, parsed, hit⟩ test ?_⟩
  rw [hit.mem, Parse.rank_value parsed.result.count rank flag, parsed.result.flag]
  by_cases size : fs.length = n <;> simp [size]

#print axioms Source.guarded
#print axioms Returned.runs
#print axioms Returned.time
#print axioms placed_run

end CVPRelease.Decode
