import ExactCVP.ReleasePeelRAMBoundary

/-! # Bounds available before executing the loop

These interfaces use only the initial dimensions, count, addresses,
quota and word widths. Every sharper frame and exact pointer in the
postcondition still refers to the actual live lengths.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.PeelRAM
open LayerInit (Source Valid nextSource)

open RouteKeysRAM.Table (bitCount bitCount_eq)

/-- A consecutive upper allocation with no dependence on any hit count. -/
def ceiling (a : Source) (B : ℕ) :=
  a.p + (a.j+1)*a.n + 2*a.u*(a.n+10) + B*(a.n+4)

def capacity (a : Source) (B : ℕ) : Window :=
  ⟨258,ceiling a B,RouteKeysRAM.payload a.n a.j a.table.coeffBits a.table.pathBits +
    bitCount a.u + bitCount (2*a.N),by decide⟩

def bankWrites := Finset.range 257 \ ({100,101,105,114,116,117,118,119} : Finset ℕ)

def arena (a : Source) (B : ℕ) := bankWrites ∪ rg a.p (ceiling a B - a.p)

variable {a : Source} {B k : ℕ} {s z : CPU} {P : Image} {m : Mem}

theorem mem_bank {q : ℕ} : q ∈ bankWrites ↔ q ≤ 256 ∧ ¬fixed q := by
  simp only [bankWrites,Finset.mem_sdiff,Finset.mem_range,Finset.mem_insert,
    Finset.mem_singleton,fixed]
  omega

theorem capacity_width (a : Source) (B : ℕ) : (capacity a B).width = width a := by
  simp only [capacity,width,bitCount_eq]

theorem capacity_enough (a : Source) (B : ℕ) : Enough (capacity a B) a B :=
  ⟨free_le ..,(capacity_width ..).ge⟩

theorem subset (h : Valid a) (high : 257 < a.p) (B : ℕ) : writes a B ⊆ arena a B := by
  intro q hit
  rw [arena,Finset.mem_union,mem_bank,mem_rg]
  by_cases low : q ≤ 256
  · exact .inl ⟨low,fun bad => writes_fixed h high bad hit⟩
  · have bounds := writes_high (Nat.lt_of_not_ge low) hit
    have last : firstFree a B ≤ ceiling a B := free_le a B
    exact .inr (by omega)

/-- An interface with a computable budget, window and write set. -/
theorem capacity_run (h : Valid a) (high : 257 < a.p) (e : Entry a B m) :
    Runs (capacity a B) program m (tickBound a B) (arena a B) (Output a B) := by
  obtain ⟨v,k,steps,le,out,fr,pre⟩ := program_run h high e
  have path : Edge.ExactRun (window a B) program m v k (writes a B) := ⟨steps,fr,pre⟩
  have ok := capacity_enough a B
  have big := (widen path ok.last ok.wide).enlarge (subset h high B)
  exact ⟨_,_,big.steps,le.trans (ticks_le ..),out,big.frame,big.writes⟩

theorem same_capacity_run (r : Physical P a B s z k) (h : Valid a) (high : 257 < a.p) :
    Runs (capacity a B) program s.mem (tickBound a B) (arena a B)
      (fun v => v = z.mem ∧ Output a B v) ∧ PrefixIn program s.mem k (arena a B) ∧
    SameOutside (arena a B) s.mem z.mem := by
  have ok := capacity_enough a B
  have path := (widen r.exactPath ok.last ok.wide).enlarge (subset h high B)
  exact ⟨⟨_,_,path.steps,r.ticks,⟨rfl,r.returned.value⟩,path.frame,path.writes⟩,
    path.writes,path.frame⟩

theorem rate_upper {n j x l X L i g A : ℕ} (hx : x ≤ X) (hl : l ≤ L) :
    tickRate n j l ≤ tickRate n j L ∧ timeRate n j x l i g A ≤ timeRate n j X L i g A := by
  have tick : tickRate n j l ≤ tickRate n j L :=
    Nat.mul_le_mul_left _ (rate_mono le_rfl hl)
  refine ⟨tick,Nat.mul_le_mul ?_ tick⟩
  unfold priceBound LayerJoin.unitBound LayerJoin.operandBound RouteKeysRAM.payload
  exact Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) _) _

/-- Large preexisting scratch words never enter the price. Only the
magnitudes in the two input columns need to be bounded. -/
theorem rates (r : Physical P a B s z k) {x l : ℕ} (hx : Edge.FitsTable x a.X)
    (hl : ∀ i, (a.R i).size ≤ l) :
    k ≤ (a.u+B+1)*tickRate a.n a.j l ∧
    z.time ≤ s.time + (a.u+B+1)*timeRate a.n a.j x l a.u.size a.N.size (address a B s.pc) := by
  obtain ⟨ticks,time⟩ := rate_upper (n := a.n) (j := a.j) (i := a.u.size) (g := a.N.size)
    (A := address a B s.pc) (a.table.coeffBits_le hx) (a.table.pathBits_le hl)
  have cost := time_le r
  rw [timeBound,bitCount_eq,bitCount_eq] at cost
  exact ⟨r.ticks.trans (Nat.mul_le_mul_left _ ticks),
    cost.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ time) _)⟩

#print axioms capacity
#print axioms arena
#print axioms capacity_run
#print axioms same_capacity_run
#print axioms rates

end CVPRelease.PeelRAM
