import ExactCVP.ReleaseWinnerRAMCollect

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

variable {W : Window} {B : Bases} {u K w k n a : ℕ}
variable {key : Fin u → ℕ} {score : Fin u → ℤ} {i : Fin u}
variable {m v z : Mem}

/-! # End-to-end execution and direct resident input -/

structure Result (m : Mem) (B : Bases) (K : ℕ) (key : Fin u → ℕ) (score : Fin u → ℤ)
    (v : Mem) : Prop where
  ready : Ready B key score v
  stream : Stream B (Winners.ids key score) v
  frame : SameOutside (writes B key (Winners.ids key score).length) m v
  saved : Preserved B key K (Winners.ids key score).length m v

theorem Result.count (h : Result m B K key score v) :
    v 220 = ((Winners.ids key score).length : ℤ) := h.stream.count

theorem Result.words (h : Result m B K key score v) :
    WordsAt v B.out ((Winners.ids key score).map fun i => (i.val : ℤ)) := h.stream.words

theorem Result.read (h : Result m B K key score v) (j : Fin (Winners.ids key score).length) :
    v (B.out+j.val) = (((Winners.ids key score).get j).val : ℤ) :=
  h.stream.ids j j.isLt

/-- A direct view using the returned physical length, with no padding. -/
def readout (B : Bases) (v : Mem) : List ℤ :=
  List.ofFn (fun j : Fin (v 220).toNat => v (B.out+j.val))

theorem Result.view (h : Result m B K key score v) :
    readout B v = (Winners.ids key score).map fun i => (i.val : ℤ) := by
  unfold readout
  rw [h.count, Int.toNat_natCast]
  rw [show (fun j : Fin (Winners.ids key score).length => v (B.out+j.val)) =
    (fun j => (((Winners.ids key score).get j).val : ℤ)) from funext h.read]
  have eq := congrArg (List.map (fun i : Fin u => (i.val : ℤ))) (List.ofFn_get (Winners.ids key score))
  rw [List.map_ofFn] at eq
  exact eq

theorem combined_sub (B : Bases) (key : Fin u → ℕ) (n : ℕ) :
    (Radix.motion ∪ (aux ∪ used B.last key)) ∪ ((Radix.motion ∪ (aux ∪ touched B key)) ∪
      (Radix.motion ∪ output B n)) ⊆ writes B key n := by
  intro j hj
  simp only [writes, regs, Finset.mem_union] at hj ⊢
  rcases hj with (h | h | h) | (h | h | h) | h | h
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inr (.inl (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inr (.inl h)
  · exact .inl (.inl h)
  · exact .inr (.inr h)

/-- Three loops on actual memory. The write prefix depends only on the observed
keys and the actual result length. All other words are framed from entry. -/
theorem winnerRAM_costed (lay : Layout W B u K) (h : Input B key score m)
    (fit : Fits K w key score) (hw : w ≤ W.width) :
    Costed W winnerRAM m (ticks u) (writes B key (Winners.ids key score).length)
      (Result m B K key score) := by
  have run : Costed W winnerRAM m (ticks u) (writes B key (Winners.ids key score).length)
      (fun v => Ready B key score v ∧ Stream B (Winners.ids key score) v) := by
    rw [ticks_eq]
    refine Costed.mono ?_ (combined_sub ..) le_rfl (fun _ _ a => a)
    apply (clear_run lay fit h).seq
    rintro s _ ⟨data, empty⟩
    apply (select_run lay fit hw data empty).seq
    rintro v _ ⟨input, table⟩
    exact collect_run lay fit ⟨input, table⟩
  exact run.result fun _ fr r => ⟨r.1, r.2, fr, preserved lay fit (ids_le key score) fr⟩

/-- The library interface retains the precise frame and write prefix. -/
theorem winnerRAM_run (lay : Layout W B u K) (h : Input B key score m)
    (fit : Fits K w key score) (hw : w ≤ W.width) :
    Runs W winnerRAM m (ticks u) (writes B key (Winners.ids key score).length)
      (Result m B K key score) :=
  (winnerRAM_costed lay h fit hw).runs

/-- The caller may also reserve fixed ranges before learning the output count. -/
theorem winnerRAM_capacity (lay : Layout W B u K) (h : Input B key score m)
    (fit : Fits K w key score) (hw : w ≤ W.width) :
    Runs W winnerRAM m (ticks u) (capacity B u K) (Result m B K key score) :=
  (winnerRAM_run lay h fit hw).mono (writes_sub fit (ids_le key score)) le_rfl (fun _ _ r => r)

def keysAt (m : Mem) (B : Bases) (u : ℕ) (i : Fin u) := (m (B.keys+i.val)).toNat
def scoresAt (m : Mem) (B : Bases) (u : ℕ) (i : Fin u) := m (B.scores+i.val)

/-- Entry assertions concern only descriptors and the two source intervals. -/
structure Raw (m : Mem) (B : Bases) (u K w : ℕ) : Prop where
  args : Args m B u
  keys : ∀ j < u, 0 ≤ m (B.keys+j) ∧ m (B.keys+j) < (K : ℤ)
  scores : ∀ j < u, bitCount (m (B.scores+j)) ≤ w

theorem Raw.input (h : Raw m B u K w) : Input B (keysAt m B u) (scoresAt m B u) m :=
  ⟨h.args, fun i => (Int.toNat_of_nonneg (h.keys i i.isLt).1).symm, fun _ => rfl⟩

theorem Raw.fit (h : Raw m B u K w) : Fits K w (keysAt m B u) (scoresAt m B u) := by
  refine ⟨fun i => ?_, fun i => h.scores i i.isLt⟩
  have := h.keys i i.isLt
  unfold keysAt
  omega

theorem winnerRAM_from_memory (lay : Layout W B u K) (h : Raw m B u K w) (hw : w ≤ W.width) :
    Runs W winnerRAM m (ticks u)
      (writes B (keysAt m B u) (Winners.ids (keysAt m B u) (scoresAt m B u)).length)
      (Result m B K (keysAt m B u) (scoresAt m B u)) :=
  winnerRAM_run lay h.input h.fit hw

#print axioms Result.view
#print axioms winnerRAM_run
#print axioms winnerRAM_capacity
#print axioms winnerRAM_from_memory

end CVPRelease.WinnerRAM
