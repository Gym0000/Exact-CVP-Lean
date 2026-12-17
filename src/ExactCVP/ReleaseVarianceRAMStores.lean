import ExactCVP.ReleaseVarianceRAMPlaced

/-! # Clock witnesses for both physical stores of a record -/

namespace CVPRelease.VarianceRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits tapeBound)
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Algorithm (init step_deterministic deterministicState run_add run_halted)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open GaussRAM (relocate Aligned PriceTrace)
open CenterRAM (image image_at relocated uses)

open GaussRAM (Counted)

variable {k H p start target j : ℕ} {i : Fin k} {W : Window} {a : Bases} {x : Data k}
  {P : Program} {s v : State} {m : Memory}

/-- The actual instruction and both its operands at an exact clock in the host. -/
def StoreAt (P : Program) (s : State) (clock pc ptr src addr : ℕ) (value : ℤ) : Prop :=
  ∃ v, run P clock s = PMF.pure v ∧ v.pc = pc ∧ v.halted = false ∧
    P[v.pc]? = some (.store ptr src) ∧ v.mem ptr = (addr : ℤ) ∧ v.mem src = value

/-- Each nine-tick save contains exactly the two indicated stores. At its
live return the pair is in memory and the denominator is saved for measurement. -/
def Visit (P : Program) (target : ℕ) (s : State) (x : Data k) (a : Bases)
    (i : Fin k) (start : ℕ) : Prop :=
  let dst := a.qs+2*i.val
  StoreAt P s (start+5) (target+5) 24 20 dst (x.q i).num ∧
  StoreAt P s (start+7) (target+7) 25 21 (dst+1) ((x.q i).den : ℤ) ∧
  ∃ z, run P (start+9) s = PMF.pure z ∧ z.pc = target+9 ∧ z.halted = false ∧
    Saved dst (x.q i) z.mem

theorem Visit.prepend (path : run P j s = PMF.pure v) (h : Visit P target v x a i start) :
    Visit P target s x a i (j+start) := by
  have extend {n pc r t b : ℕ} {z : ℤ} (e : StoreAt P v n pc r t b z) :
      StoreAt P s (j+n) pc r t b z := by
    obtain ⟨u, r, rest⟩ := e
    exact ⟨u, by rw [run_add, path, PMF.pure_bind, r], rest⟩
  obtain ⟨num, den, z, done, out⟩ := h
  refine ⟨?_, ?_, z, ?_, out⟩
  · rw [Nat.add_assoc]
    exact extend num
  · rw [Nat.add_assoc]
    exact extend den
  · rw [Nat.add_assoc, run_add, path, PMF.pure_bind, done]

theorem save_count (m : Memory) : Counted save m 9 (fun _ => True) := by
  have h : Counted (block destOps) m 5 (fun _ => True) :=
    Counted.of_block destOps rfl trivial
  apply h.seq (j := 4)
  intro u _
  have first : Counted (block putNum) u 2 (fun _ => True) :=
    Counted.of_block putNum rfl trivial
  exact first.seq fun _ _ => Counted.of_block putDen rfl trivial

theorem save_visit (l : Layout W a k H p) (i : Fin k) (idx : m 211 = (i.val : ℤ))
    (base : m 252 = (a.qs : ℤ)) (num : m 20 = (x.q i).num)
    (den : m 21 = ((x.q i).den : ℤ)) (fit : ratBits (x.q i) ≤ rawWidth H) :
    ∃ u, Steps W save m u 9 ∧ Saved (a.qs+2*i.val) (x.q i) u ∧
      SameOutside (saveWrites (a.qs+2*i.val)) m u ∧
      ∀ s : State, s.mem = m → s.halted = false → ∀ P,
        At P s.pc (fragment ctl (lowered save) s.pc) → Visit P s.pc s x a i 0 := by
  obtain ⟨u, path, saved, frame, _⟩ := (save_count m).exact_of_runs
    (save_run l i idx base num den fit)
  refine ⟨u, path, saved, frame, ?_⟩
  intro s hm live P code
  obtain ⟨z, mem, pc, alive, span⟩ := path s hm
  have dest : Counted (block destOps) m 5 (fun v => v = evalBlock destOps m) :=
    Counted.of_block destOps rfl rfl
  obtain ⟨v, first, pos, active, data⟩ := dest P s hm live code.first
  have pos5 : v.pc = s.pc+5 := pos
  have base0 : v.mem 24 = ((a.qs+2*i.val : ℕ) : ℤ) := by
    simp [data, destOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, idx, base, two_mul]
  have payload : v.mem 20 = (x.q i).num := by
    simp [data, destOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, num]
  have sub : At P v.pc (fragment ctl (lowered (block putNum)) v.pc) := pos ▸ code.second.first
  have store : P[v.pc]? = some (.store 24 20) := sub 0 (by change 0 < 2; decide)
  have head : Counted (block putNum) v.mem 2 (fun w => w = evalBlock putNum v.mem) :=
    Counted.of_block putNum rfl rfl
  obtain ⟨w, second, next, running, wmem⟩ := head P v rfl active sub
  have pos7 : w.pc = s.pc+7 := by rw [next, pos5]; rfl
  have after : At P w.pc (fragment ctl (lowered (block putDen)) w.pc) := by
    rw [next, pos]
    exact code.second.second
  have store' : P[w.pc]? = some (.store 25 21) := after 0 (by change 0 < 2; decide)
  have hi := l.qsHigh
  have addr : ∀ {r : ℕ}, r ≤ 256 → r ≠ a.qs+2*i.val := by intros; omega
  have keep (r : ℕ) (hr : r ≤ 256) (ne : r ≠ 20) : w.mem r = v.mem r := by
    have cv : ((a.qs : ℤ) + 2*i.val).toNat = a.qs+2*i.val := by omega
    simp [wmem, putNum, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, ne, base0, cv, addr hr]
  refine ⟨⟨v, first, pos5, active, store, base0, payload⟩,
    ⟨w, ?_, pos7, running, store', ?_, ?_⟩, z, (span P live code _ le_rfl).run, pc,
    alive live, mem.symm ▸ saved⟩
  · change run P (5+2) s = _
    rw [run_add, first, PMF.pure_bind, second]
  · rw [keep 25 (by decide) (by decide)]
    simp [data, destOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, idx, base, two_mul]
  · rw [keep 21 (by decide) (by decide)]
    simp [data, destOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, den]

#print axioms save_count
#print axioms save_visit

end CVPRelease.VarianceRAM
