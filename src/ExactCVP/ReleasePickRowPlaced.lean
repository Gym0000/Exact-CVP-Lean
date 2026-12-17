import ExactCVP.ReleasePickRowBudget

/-! Returning fragments in arbitrary hosts. The price is for the same execution as the postcondition. -/

namespace CVPRelease.PickRow

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm (run_add)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)

/-- One return state for every placement in a host at this PC. -/
structure Return (W : Window) (t : Text) (s z : State) (fuel : ℕ) (E : Finset ℕ) : Prop where
  start : s.halted = false
  steps : Steps W t s.mem z.mem fuel
  pc : z.pc = s.pc + (lowered t).size
  live : z.halted = false
  frame : SameOutside E s.mem z.mem
  written : PrefixIn t s.mem fuel E
  placed : ∀ P, At P s.pc (fragment ctl (lowered t) s.pc) →
    ∀ L, s.pc + (lowered t).size ≤ L → Span W L P s z fuel

variable {P : Program} {s y z : State} {W : Window} {t t' : Text}
    {fuel j cap price : ℕ} {E F : Finset ℕ} {u : Memory}

theorem returning (live : s.halted = false) (steps : Steps W t s.mem u fuel)
    (fr : SameOutside E s.mem u) (wr : PrefixIn t s.mem fuel E) :
    ∃ z, z.mem = u ∧ Return W t s z fuel E := by
  obtain ⟨z, mem, pc, running, all⟩ := steps s rfl
  subst u
  exact ⟨z, rfl, live, steps, pc, running live, fr, wr, fun P => all P live⟩

theorem Return.seq (f : Return W t s y fuel E) (g : Return W t' y z j F) :
    Return W (.seq t t') s z (fuel+j) (E ∪ F) := by
  refine ⟨f.start, f.steps.seq g.steps, ?_, g.live, f.frame.union_trans g.frame,
    prefixIn_seq f.steps f.written g.written, ?_⟩
  · rw [g.pc, f.pc, Nat.add_assoc]
    rfl
  · intro host code L fit
    change s.pc + ((lowered t).size + (lowered t').size) ≤ L at fit
    have second : At host y.pc (fragment ctl (lowered t') y.pc) := f.pc ▸ code.second
    exact (f.placed host code.first L (by omega)).join (g.placed host second L (by rw [f.pc]; omega))

theorem Return.runs {post : Memory → Prop} (f : Return W t s z fuel E)
    (limit : fuel ≤ cap) (result : post z.mem) : Runs W t s.mem cap E post :=
  ⟨z.mem, fuel, f.steps, limit, result, f.frame, f.written⟩

/-- Full charge of a deterministic call. In particular the host need not
end at the return PC. Prefix bounds and the instruction sum include the jumps. -/
structure Charged (W : Window) (P : Program) (t : Text) (s z : State)
    (fuel cap price : ℕ) (E : Finset ℕ) : Prop extends Return W t s z fuel E where
  atPC : At P s.pc (fragment ctl (lowered t) s.pc)
  count : fuel ≤ cap
  returned : run P fuel s = PMF.pure z
  stores : WritePrefix P s fuel E
  bounds : PrefixBounds P s fuel W.hi (W.env (s.pc+(lowered t).size)).width
  trace : ∃ q ops, GaussRAM.PriceTrace P s z fuel q ops ∧
    z.time = s.time + ∑ i ∈ Finset.range fuel, instructionCost (q i).mem (ops i)
  time : z.time ≤ s.time + W.unit (s.pc+(lowered t).size) * fuel
  cost : z.time ≤ s.time + price
  peak : z.peak ≤ max s.peak (space s.mem + 2*price)

theorem Return.charge (f : Return W t s z fuel E) (clean : coinFree (lowered t) = true)
    (count : fuel ≤ cap) (rate : W.unit (s.pc+(lowered t).size) * cap ≤ price)
    (code : At P s.pc (fragment ctl (lowered t) s.pc)) :
    Charged W P t s z fuel cap price E := by
  have span := f.placed P code _ le_rfl
  obtain ⟨q, ops, trace⟩ := WeighAll.trace_of_steps clean f.steps f.start code span.run
  have time := span.time.trans (Nat.add_le_add_left ((Nat.mul_le_mul_left _ count).trans rate) _)
  exact ⟨f, code, count, span.run, f.written P s rfl f.start code, span.prefix,
    ⟨q,ops,trace,trace.time⟩, span.time, time, (WeighAll.trace_peak trace).trans (by omega)⟩

theorem Charged.during (f : Charged W P t s z fuel cap price E)
    (hj : j ≤ fuel) (hv : y ∈ (run P j s).support) : SameOutside E s.mem y.mem :=
  f.stores.frame j hj y hv

theorem Charged.resume (f : Charged W P t s z fuel cap price E) (extra : ℕ) :
    run P (fuel+extra) s = run P extra z := by
  rw [run_add, f.returned, PMF.pure_bind]

variable {d r D k Y : ℕ} {x : Leaf d r D k} {a : Bases}

def Leaf.prefixWindow (x : Leaf d r D k) (a : Bases) (Y : ℕ) :=
  x.window a (prefixWidth x.xs.length x.p Y)

/-- A handoff usable at the next instruction of any enclosing program. -/
theorem placed (b : Separated x a) (hv : 0 < x.V) (hy : x.Small Y) (h : Input x a s.mem)
    (live : s.halted = false) :
    ∃ z, Handoff x a z.mem ∧ ∀ P, At P s.pc (fragment ctl (lowered pickAndCopy) s.pc) →
      Charged (x.prefixWindow a Y) P pickAndCopy s z x.batch.ticks x.cost
        (x.prefixTime a s.pc Y) (writes a.vec (15*d+r) k) ∧
      Ticket.Executed P (writes a.vec (15*d+r) k) s x.batch.ticks (x.batch.reads a) ∧
      ∀ j ≤ x.batch.ticks, ∀ v ∈ (run P j s).support, Input x a v.mem ∧
        (∀ l, 248 ≤ l → l ≤ 255 → l ≠ 253 → v.mem l = s.mem l) ∧
        ∀ l, 256 < l → (l < a.vec+k ∨ a.vec+(15*d+r) ≤ l) → v.mem l = s.mem l := by
  obtain ⟨u,path,out⟩ := handoff_path b hv hy le_rfl h
  obtain ⟨z,mem,f⟩ := returning live path.steps path.frame path.prefixIn
  subst u
  refine ⟨z, out, fun host code => ?_⟩
  have rate := price_le hv a s.pc (prefixWidth x.xs.length x.p Y)
    (size := 103) (by decide) (cost_le hv)
  rw [← ScalarBounds.bits_eq_size x.xs.length] at rate
  have pay := f.charge prefix_clean (ticks_le x.batch) rate code
  refine ⟨pay, path.trace host s rfl live code, fun _ hj _ hy' => ?_⟩
  have fr := pay.during hj hy'
  exact ⟨h.frame b fr, fun l lo hi ne => descriptors b.vecHigh fr l (by omega),
    fun _ high away => kept fr high away⟩

end CVPRelease.PickRow
