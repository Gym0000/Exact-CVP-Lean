import ExactCVP.ReleaseDenomRAMLoops

/-!
# The complete indirect access schedule

Each element describes the opcode fetched at that tick, including tests,
back edges and exits. The two passes visit exactly the same decreasing
sequence of pair indices.
-/

namespace CVPRelease.DenomRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun Observed)

variable {W : Window} {m u : Memory} {s dst l w : ℕ} {q : Fin l → Pair}

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open Edge (Log loopLog loopLog_length)
open Chunks (Access indirect blockLog)

def factorLog (s : ℕ) (q : Fin l → Pair) (i : Fin l) : Log :=
  [none, none, none, none, some (.read (s+2*i.val+1) (q i).den), none]

def scaleLog (s dst : ℕ) (q : Fin l → Pair) (i : Fin l) : Log :=
  [none, none, none, none, some (.read (s+2*i.val+1) (q i).den),
    some (.read (s+2*i.val) (q i).num), none, none, none,
    some (.write (dst+i.val) (scaled q i))]

def firstLog (s : ℕ) (q : Fin l → Pair) : Log :=
  [none, none, none] ++ loopLog (factorLog s q) l le_rfl

def secondLog (s dst : ℕ) (q : Fin l → Pair) : Log :=
  [none] ++ loopLog (scaleLog s dst q) l le_rfl

def schedule (s dst : ℕ) (q : Fin l → Pair) : Log := firstLog s q ++ secondLog s dst q

theorem firstLog_length (s : ℕ) (q : Fin l → Pair) : (firstLog s q).length = firstTicks l := by
  rw [firstLog, List.length_append, loopLog_length (ticks := 6) (fun _ => rfl)]
  rfl

theorem schedule_length (s dst : ℕ) (q : Fin l → Pair) :
    (schedule s dst q).length = ticks l := by
  rw [schedule, List.length_append, firstLog_length, secondLog, List.length_append,
    loopLog_length (ticks := 10) (fun _ => rfl)]
  rfl

theorem addr_observed (m : Memory) : Observed (block addrOps) m [none, none, none, none] :=
  Observed.ops _ (by simp [addrOps, Named.Op.lower]) rfl

theorem factor_observed (lay : Layout W s dst l) (i : Fin l)
    (h : Multiplying s dst q (i.val+1) m) : Observed factorBody m (factorLog s q i) := by
  obtain ⟨a, path, _, ptr⟩ := addr_exact i lay h.input.src h.live
  have entry := h.input.keep lay ((path.enlarge addr_first).frame.mono Finset.subset_union_left)
  have read : Observed (block factorOps) a [some (.read (s+2*i.val+1) (q i).den), none] := by
    apply Observed.ops _ (by simp [factorOps, Named.Op.lower])
    simp [factorOps, blockLog, Named.Op.lower, instruction, indirect, ptr.effective.2, entry.den i]
  exact (addr_observed m).seq path rfl read

theorem scale_observed (lay : Layout W s dst l) (i : Fin l)
    (h : Filling s dst q (i.val+1) m) (wide : payload q ≤ (W.env 0).width) :
    Observed scaleBody m (scaleLog s dst q i) := by
  obtain ⟨a, addr, live, ptr⟩ := addr_exact i lay h.input.src h.live
  have entry := h.input.keep lay ((addr.enlarge addr_second).frame.mono second_subset)
  obtain ⟨b, scale, next, value, _⟩ := scale_exact i lay entry live ptr wide
  have reads : Observed (block scaleOps) a [some (.read (s+2*i.val+1) (q i).den),
      some (.read (s+2*i.val) (q i).num), none, none] := by
    have ne : s+2*i.val ≠ 23 := by have := lay.srcLow; omega
    apply Observed.ops _ (by simp [scaleOps, Named.Op.lower])
    simp [scaleOps, blockLog, Named.Op.lower, instruction, eval, indirect, Finsupp.update_apply,
      ptr.effective.1, ptr.effective.2, ne, entry.den i, entry.num i]
  have store : Observed (block storeOps) b [none, some (.write (dst+i.val) (scaled q i))] := by
    have dest := (scale.frame 212 (by decide)).trans entry.dest
    have eff : ((dst : ℤ) + i.val).toNat = dst + i.val := by omega
    apply Observed.ops _ (by simp [storeOps, Named.Op.lower])
    simp [storeOps, blockLog, Named.Op.lower, instruction, eval, indirect, Finsupp.update_apply,
      dest, next.count, value, eff]
  exact (addr_observed m).seq addr rfl (reads.seq scale rfl store)

theorem pass1_accesses (lay : Layout W s dst l) (input : Ready s dst q m)
    (wide : payload q ≤ (W.env 0).width) : Observed pass1 m (firstLog s q) := by
  obtain ⟨a, init, start⟩ := Multiplying.start input lay
  have head : Observed (block initOps) m [none,none,none] :=
    Observed.ops _ (by simp [initOps, Named.Op.lower]) rfl
  exact head.seq init rfl (Observed.countdown (reg := 21) (I := Multiplying s dst q)
    (f := factorLog s q) (ticks := 6) (fun _ => rfl)
    (fun _ _ inv => inv.live.count) (fun _ _ inv => inv.control lay)
    (fun _ _ hk inv => inv.round lay wide hk)
    (fun i _ inv => factor_observed lay i inv) start)

theorem pass2_accesses (lay : Layout W s dst l) (input : Multiplied s dst q m)
    (wide : payload q ≤ (W.env 0).width) : Observed pass2 m (secondLog s dst q) := by
  obtain ⟨a, reset, start⟩ := Filling.start input lay
  have head : Observed (block resetOps) m [none] :=
    Observed.ops _ (by simp [resetOps, Named.Op.lower]) rfl
  exact head.seq reset rfl (Observed.countdown (reg := 21) (I := Filling s dst q)
    (f := scaleLog s dst q) (ticks := 10) (fun _ => rfl)
    (fun _ _ inv => inv.live.count) (fun _ _ inv => inv.control lay)
    (fun _ _ hk inv => inv.round lay wide hk)
    (fun i _ inv => scale_observed lay i inv wide) start)

/-- Observations refer to all supported states of the real host program. -/
theorem denom_accesses (lay : Layout W s dst l) (input : Ready s dst q m)
    (wide : payload q ≤ (W.env 0).width) : Observed denomText m (schedule s dst q) := by
  obtain ⟨a, first, done⟩ := pass1_exact lay input wide
  exact (pass1_accesses lay input wide).seq first (firstLog_length ..)
    (pass2_accesses lay done wide)

def storeAddress : Option Access → Option ℕ
  | some (.write a _) => some a
  | _ => none

/-- Every output slot is actually stored once, even when its new value
equals the old word, and even if that word is zero. -/
theorem stores_exact (s dst : ℕ) (q : Fin l → Pair) :
    (schedule s dst q).filterMap storeAddress = (List.range l).reverse.map (dst + ·) := by
  have first (j : ℕ) (hj : j ≤ l) :
      (loopLog (factorLog s q) j hj).filterMap storeAddress = [] := by
    induction j with
    | zero => rfl
    | succ j ih => exact ih (Nat.le_of_succ_le hj)
  have second (j : ℕ) (hj : j ≤ l) :
      (loopLog (scaleLog s dst q) j hj).filterMap storeAddress =
        (List.range j).reverse.map (dst + ·) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.map_append]
      exact congrArg (List.cons (dst+j)) (ih (Nat.le_of_succ_le hj))
  rw [schedule, List.filterMap_append, firstLog, secondLog, List.filterMap_append,
    List.filterMap_append, first, second]
  rfl

/-- A fetched load reads the original source. A fetched store carries the
specified signed result. No indirect access can target a low register. -/
def Allowed (m : Memory) (s dst : ℕ) (q : Fin l → Pair) : Option Access → Prop
  | none => True
  | some (.read a z) => a ∈ rg s (2*l) ∧ m a = z ∧ bits z ≤ payload q
  | some (.write a z) => ∃ i : Fin l, a = dst+i.val ∧ z = scaled q i ∧ bits z ≤ payload q

theorem schedule_allowed (input : Ready s dst q m) :
    ∀ a ∈ schedule s dst q, Allowed m s dst q a := by
  have no : Allowed m s dst q none := trivial
  have den (i : Fin l) : Allowed m s dst q (some (.read (s+2*i.val+1) (q i).den)) :=
    ⟨mem_rg.mpr (by omega), input.den i, (pair_bits q i).2⟩
  have num (i : Fin l) : Allowed m s dst q (some (.read (s+2*i.val) (q i).num)) :=
    ⟨mem_rg.mpr (by omega), input.num i, (pair_bits q i).1⟩
  have put (i : Fin l) : Allowed m s dst q (some (.write (dst+i.val) (scaled q i))) :=
    ⟨i, rfl, rfl, scaled_bits q i⟩
  rw [schedule, List.forall_mem_append, firstLog, secondLog, List.forall_mem_append,
    List.forall_mem_append]
  exact ⟨⟨by simp [no], Edge.loopLog_all no (fun i => by simp [factorLog, den, no]) _ _⟩,
    ⟨by simp [no], Edge.loopLog_all no (fun i => by simp [scaleLog, den, num, put, no]) _ _⟩⟩

#print axioms denom_accesses
#print axioms stores_exact
#print axioms schedule_allowed

end CVPRelease.DenomRAM
