import ExactCVP.ReleaseWinnerRAMSpace

namespace CVPRelease.WinnerRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open StableLast (Area)
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, bits → bitCount,
  addressBits → addrBits, run → execute
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → opWrite

/-! # Arbitrary placement, including prefix frames, actual time and peak -/

open LinftySVP.Algorithm renaming space → ramSpace, Instr → Ins, instructionCost → cost
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)

variable {W : Window} {B : Bases} {u K w L k : ℕ}
variable {key : Fin u → ℕ} {score : Fin u → ℤ} {P : Prog} {s z : CPU}

structure PrefixResult (W : Window) (B : Bases) (K : ℕ) (key : Fin u → ℕ)
    (score : Fin u → ℤ) (L : ℕ) (s v : CPU) (j : ℕ) : Prop where
  frame : SameOutside (writes B key (Winners.ids key score).length) s.mem v.mem
  input : Input B key score v.mem
  saved : Preserved B key K (Winners.ids key score).length s.mem v.mem
  time : v.time ≤ s.time + bitPrice W L * j
  small : Temporaries W s.mem v.mem
  space : ramSpace v.mem ≤ ramSpace s.mem + extraSpace W u

/-- A returning call in an arbitrary larger physical program. All fields use
the same actual tick count k, including the charge and support-wise bounds. -/
structure Placed (W : Window) (B : Bases) (K : ℕ) (key : Fin u → ℕ)
    (score : Fin u → ℤ) (L : ℕ) (P : Prog) (s z : CPU) (k : ℕ) : Prop where
  path : DistinctRows.Placed W L winnerRAM P s z k (ticks u)
    (writes B key (Winners.ids key score).length)
  result : Result s.mem B K key score z.mem
  prices : AtSteps P k s (Priced W L)
  every : ∀ j ≤ k, ∀ v ∈ (execute P j s).support, PrefixResult W B K key score L s v j
  charge : z.time ≤ s.time + bitPrice W L * k
  peak : z.peak ≤ max s.peak (ramSpace s.mem + extraSpace W u)

theorem winnerRAM_placed (lay : Layout W B u K) (h : Input B key score s.mem)
    (fit : Fits K w key score) (hw : w ≤ W.width)
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) (limit : s.pc+82 ≤ L) :
    ∃ z k, Placed W B K key score L P s z k := by
  obtain ⟨v, k, steps, hk, result, frame, pre, meter⟩ := winnerRAM_costed lay h fit hw
  have exactRun : Edge.ExactRun W winnerRAM s.mem v k
      (writes B key (Winners.ids key score).length) := ⟨steps, frame, pre⟩
  obtain ⟨z, pc, running, post, span, time, bounded, keep⟩ :=
    exactRun.placed result P s rfl live code L limit
  have prices := meter P s rfl live code L limit
  have every : ∀ j ≤ k, ∀ t ∈ (execute P j s).support, PrefixResult W B K key score L s t j := by
    intro j hj t ht
    have fr := keep j hj t ht
    have input := h.keep lay (fr.mono (writes_sub fit (ids_le key score)))
    obtain ⟨cost', small⟩ := prefix_bound prices hj ht
    exact ⟨fr, input, preserved lay fit (ids_le key score) fr, cost', small,
      sparse_space lay fit fr small⟩
  have hz : z ∈ (execute P k s).support := by rw [span.run]; simp
  exact ⟨z, k, ⟨hk, span.run, pc, running, span, time,
    time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _),
    post.frame, pre, bounded, keep⟩, post, prices, every, (every _ le_rfl z hz).time,
    peak_bound (fun j hj t ht => (every j hj t ht).space) hz⟩

namespace Placed

variable (h : Placed W B K key score L P s z k)
include h

theorem pc : z.pc = s.pc + 82 := h.path.pc

theorem ticks_le : k ≤ 69*u + 19 := h.path.bound

theorem time_le : z.time ≤ s.time +
    (1 + 3 * addrBits (max W.hi L) + 2 * (W.width + addrBits W.hi + 2)) * (69*u+19) := by
  rw [← bitPrice_eq]
  exact h.charge.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h.ticks_le) _)

theorem prefixIn : PrefixIn winnerRAM s.mem k (writes B key (Winners.ids key score).length) :=
  h.path.prefixIn

theorem writePrefix : WritePrefix P s k (writes B key (Winners.ids key score).length) :=
  h.path.writes

/-- Each fetched instruction has the stated charge and operand bounds.
The conclusion on writes applies even when the stored value equals the old word. -/
theorem instruction {j : ℕ} (hj : j < k) {v : CPU} (hv : v ∈ (execute P j s).support)
    (running : v.halted = false) {op : Ins} (fetch : P[v.pc]? = some op) :
    cost v.mem op ≤ bitPrice W L ∧
    (∀ a ∈ memoryAddresses v.mem op, a < W.hi) ∧
    (∀ x ∈ operands v.mem op, bitCount x ≤ W.width + addrBits W.hi + 2) ∧
    ∀ a, writeTarget v.mem op = some a →
      a ∈ writes B key (Winners.ids key score).length ∧
      bitCount ((op.exec v.pc v.mem).2 a) ≤ W.width + addrBits W.hi + 3 := by
  have p := h.prices j hj v hv running op fetch
  have bounds := h.path.span.prefix j hj v hv running op fetch
  refine ⟨p.cost_le, ?_, ?_, fun a hit => ⟨h.writePrefix j hj v hv running op fetch a hit, ?_⟩⟩
  · cases op <;> simp [LinftySVP.WordRAM.Compiler.InstructionBounds, memoryAddresses] at bounds ⊢ <;>
      omega
  · rw [← operandWidth_eq]
    exact p.2.2
  · simpa only [tempWidth, operandWidth_eq, Nat.add_assoc] using p.written v.pc a hit

end Placed

/-- Raw resident arrays and arbitrary caller code, with the explicit budget. -/
theorem winnerRAM_from_memory_placed (lay : Layout W B u K) (h : Raw s.mem B u K w)
    (hw : w ≤ W.width) (live : s.halted = false) (code : AtPC P s.pc (program s.pc))
    (limit : s.pc+82 ≤ L) :
    let key := keysAt s.mem B u
    let score := scoresAt s.mem B u
    let ids := Winners.ids key score
    ∃ z k, Placed W B K key score L P s z k ∧ z.pc = s.pc+82 ∧
      execute P k s = PMF.pure z ∧ z.halted = false ∧
      z.mem 220 = (ids.length : ℤ) ∧ WordsAt z.mem B.out (ids.map fun i => (i.val : ℤ)) ∧
      k ≤ 69*u+19 ∧ z.time ≤ s.time +
        (1 + 3 * addrBits (max W.hi L) + 2 * (W.width + addrBits W.hi + 2)) * (69*u+19) := by
  obtain ⟨z, k, p⟩ := winnerRAM_placed lay h.input h.fit hw live code limit
  exact ⟨z, k, p, p.pc, p.path.path, p.path.live, p.result.count, p.result.words,
    p.ticks_le, p.time_le⟩

#print axioms winnerRAM_placed
#print axioms Placed.instruction
#print axioms winnerRAM_from_memory_placed

end CVPRelease.WinnerRAM
