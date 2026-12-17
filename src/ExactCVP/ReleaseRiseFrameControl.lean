import ExactCVP.ReleaseRiseFramePlaced

/-! # Write prefixes, real indirect accesses and clock bounds -/

namespace CVPRelease.RiseFrame

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_seq fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg)
open Spec (Coeff)
open FlagImage (Local Stage)

open LinftySVP.Algorithm (run_add)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
variable {F G R k w i j : ℕ} {m u v a b : Memory} {W : Window}
  {H : Program} {s t x y z : State} {xs : List (Coeff k)}

theorem Prologue.control (p : Prologue H F s x) :
    Runs (beforeWindow F s.mem) enter s.mem 31 (entryWrites F)
      (fun a => a = x.mem ∧ Call F s.mem a) ∧
    PrefixIn enter s.mem 31 (entryWrites F) ∧
    WritePrefix H s 31 (entryWrites F) ∧ SameOutside (entryWrites F) s.mem x.mem ∧
    ∀ j ≤ 31, ∀ t ∈ (run H j s).support, SameOutside (entryWrites F) s.mem t.mem ∧
      Prior F s.mem t.mem := by
  have wr := p.path.writes H s rfl p.start (by rw [enter_image]; exact p.site)
  refine ⟨p.path.runs ⟨rfl,p.call⟩,p.path.writes,wr,p.path.frame,?_⟩
  intro j hj t ht
  have fr := wr.frame j hj t ht
  exact ⟨fr,fun _ lo hi => fr _ (by rw [mem_entry]; omega)⟩

theorem Epilogue.control (p : Epilogue H F m y z) :
    Runs (afterWindow F m y.mem) leave y.mem 31 exitWrites
      (fun v => v = z.mem ∧ Return F m y.mem v) ∧
    PrefixIn leave y.mem 31 exitWrites ∧ WritePrefix H y 31 exitWrites ∧
    SameOutside exitWrites y.mem z.mem ∧
    ∀ j ≤ 31, ∀ t ∈ (run H j y).support, SameOutside exitWrites y.mem t.mem ∧
      t.mem 159 = y.mem 159 ∧ ∀ i ≥ 219, t.mem i = y.mem i := by
  have wr := p.path.writes H y rfl p.start (by rw [leave_image]; exact p.site)
  refine ⟨p.path.runs ⟨rfl,p.result⟩,p.path.writes,wr,p.path.frame,?_⟩
  intro j hj t ht
  have fr := wr.frame j hj t ht
  exact ⟨fr,fr _ (by decide),fun _ lo => fr _ (by rw [mem_exit]; omega)⟩

theorem Prologue.store (p : Prologue H F s x) (hi : i < fields.length)
    (seen : t ∈ (run H (3*i+2) s).support) :
    Chunks.indirect t.mem H[t.pc]? = some (.write (F+i) (s.mem fields[i].val)) := by
  obtain ⟨_,q,_⟩ := p.split
  exact q.store_at hi seen

/-- At the actual load the temporary holds F+i and 159 still holds F.
The word read has the original signed value even if the worker used the cell. -/
theorem Epilogue.load (p : Epilogue H F m y z) (hi : i < fields.length)
    (seen : t ∈ (run H (4+(3*i+2)) y).support) :
    t.mem 159 = (F : ℤ) ∧
    Chunks.indirect t.mem H[t.pc]? = some (.read (F+i) (m fields[i].val)) := by
  obtain ⟨u,mv,_,saved,q⟩ := p.split
  rw [run_add,mv,PMF.pure_bind] at seen
  have eq : u.mem (F+i) = m fields[i].val := saved.order i hi
  rw [← eq]
  exact ⟨q.prefix_pointer (by omega) seen,q.load_at hi seen⟩

theorem Epilogue.before_load (p : Epilogue H F m y z) :
    ∃ t, run H 4 y = PMF.pure t ∧ t.pc = y.pc+4 ∧ t.halted = false ∧
      t.mem 164 = y.mem 113 ∧ t.mem 167 = y.mem 218 ∧ t.mem 168 = y.mem 41 ∧
      t.mem 218 = y.mem 218 ∧ Saved F m t.mem ∧ run H 27 t = PMF.pure z := by
  obtain ⟨u,mv,c,saved,q⟩ := p.split
  have eq : z.pc = u.pc+27 := q.next
  have pc := p.pc
  exact ⟨u,mv,by omega,q.start,c.frontier,c.rows,c.count,c.frame 218 (by decide),saved,q.run_eq⟩

theorem Prologue.paid (p : Prologue H F s x) (fit : savedWidth s.mem ≤ w) :
    Local H s x (enterBound F w) := by
  have bound : x.time ≤ s.time + enterBound F w := by
    rw [p.clock,enterBound,← Nat.add_assoc s.time (spillBound F w)]
    exact Nat.add_le_add_right (Nat.add_le_add_left (spillCost_le p.call.high fit) _) _
  have mem : x ∈ (run H 31 s).support := by rw [p.run_eq,PMF.mem_support_pure_iff]
  exact ⟨⟨31,Nat.le_of_add_le_add_left ((PublicCopy.live_ticks mem p.live).trans bound),
    p.run_eq⟩,bound,p.live⟩

theorem Epilogue.paid {r : ℕ} (p : Epilogue H F m y z) (fit : savedWidth m ≤ w)
    (out : outputWidth y.mem ≤ r) : Local H y z (leaveBound F w r) := by
  have bound : z.time ≤ y.time + leaveBound F w r := by
    rw [p.clock,leaveBound,← Nat.add_assoc y.time (69 + 3*r)]
    exact Nat.add_le_add (Nat.add_le_add_left (copyCost_le out) _)
      (spillCost_le p.result.saved.high fit)
  have mem : z ∈ (run H 31 y).support := by rw [p.run_eq,PMF.mem_support_pure_iff]
  exact ⟨⟨31,Nat.le_of_add_le_add_left ((PublicCopy.live_ticks mem p.live).trans bound),
    p.run_eq⟩,bound,p.live⟩

#print axioms Prologue.control
#print axioms Epilogue.control
#print axioms Prologue.store
#print axioms Epilogue.load
#print axioms Epilogue.before_load
#print axioms Prologue.paid
#print axioms Epilogue.paid

end CVPRelease.RiseFrame
