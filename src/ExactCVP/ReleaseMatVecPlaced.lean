import ExactCVP.ReleaseMatVecFetch
import ExactCVP.ReleaseMatVecFinish

/-! # Prefix guarantees and charged spans in any caller -/

namespace CVPRelease.MatVec

open LinftySVP.Algorithm (bits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge
open scoped Matrix
open GDD.External.SD16
open NetTape (Call Plan)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open Chunks (indirect)

variable {W : Window} {s : Memory} {p q r m n w L k : ℕ} {a : ℤ} {ok : Bool}
  {D : Mat m n} {x : Vec n} {P : Program} {t : State} {b : Text}

/-- This covers every address touched by the actual instruction, including
direct operands, the destination and any effective indirect address. -/
def AvoidsInputs (P : Program) (t : State) (k p q m n : ℕ) : Prop :=
  ∀ j < k, ∀ v ∈ (run P j t).support, ∀ i, P[v.pc]? = some i →
    ∀ d ∈ memoryAddresses v.mem i, d ∉ rg p (m*n) ∧ d ∉ rg q n

theorem avoids_of_stores {E : Finset ℕ} {u : Memory} (lay : Layout W p q r m n)
    (path : ExactRun W b s u k E) (hm : t.mem = s) (live : t.halted = false)
    (code : At P t.pc (fragment ctl (lowered b) t.pc))
    (obs : ∀ j < k, ∀ v ∈ (run P j t).support, ZeroStore r m (indirect v.mem P[v.pc]?)) :
    AvoidsInputs P t k p q m n := by
  intro j hj v hv i fetch d hd
  obtain ⟨op, inside, eq⟩ := fetch_local path hm live code j hj v hv
  rw [fetch] at eq
  obtain rfl := Option.some.inj eq
  have access := obs j hj v hv
  rw [fetch] at access
  rcases zero_addresses (direct_low _ _ _ inside) access d hd with low | dst
  · have ph := lay.matrixHigh
    have qh := lay.vectorHigh
    rw [mem_rg, mem_rg]
    omega
  · exact ⟨Finset.disjoint_left.mp lay.matrixFree.symm dst,
      Finset.disjoint_left.mp lay.vectorFree.symm dst⟩

theorem raw_reject_avoids (lay : Layout W p q r m n) (args : Args p q r m n a false s)
    (ha : bits a ≤ w) (hw : 3*w ≤ W.width) (hm : t.mem = s) (live : t.halted = false)
    (code : At P t.pc (rawProgram t.pc)) : AvoidsInputs P t (ticks m 0) p q m n := by
  obtain ⟨_, path, _, _⟩ := reject_exact lay args (factor_bits true ha) hw
  exact avoids_of_stores lay path hm live code
    (reject_no_load lay args (factor_bits true ha) hw P t hm live code)

theorem decode_reject_avoids (lay : Layout W p q r n n) (args : Args p q r n n a false s)
    (hm : t.mem = s) (live : t.halted = false) (code : At P t.pc (decodeProgram t.pc)) :
    AvoidsInputs P t (ticks n 0+4) p q n n := by
  obtain ⟨_, path, _, _⟩ := decode_reject_exact lay args
  exact avoids_of_stores lay path hm live code (decode_reject_no_load lay args P t hm live code)

/-- The count is the actual executed count. The PMF, prefix operand bounds
and charged time all refer to this same execution. -/
structure Returned (W : Window) (L : ℕ) (P : Program) (t z : State)
    (p q r n size k width : ℕ) (y : Vec m) : Prop where
  pc : z.pc = t.pc + size
  live : z.halted = false
  result : RowAt z.mem r y
  widthBound : ∀ i : Fin m, bits (z.mem (r+i.val)) ≤ width
  span : Span W L P t z k
  execution : run P k t = PMF.pure z
  charged : z.time ≤ t.time + W.unit L * k
  writesOnly : WritePrefix P t k (writes r m)
  frame : ∀ j ≤ k, ∀ v ∈ (run P j t).support, SameOutside (writes r m) t.mem v.mem
  preserved : ∀ j ≤ k, ∀ v ∈ (run P j t).support,
    (∀ d, 210 ≤ d → d ≤ 255 → v.mem d = t.mem d) ∧
    (∀ d ∈ rg p (m*n), v.mem d = t.mem d) ∧ (∀ d ∈ rg q n, v.mem d = t.mem d)

theorem placed {u : Memory} {y : Vec m} {width : ℕ} (lay : Layout W p q r m n)
    (path : ExactRun W b t.mem u k (writes r m)) (out : RowAt u r y) (bound : Fits width y)
    (live : t.halted = false) (code : At P t.pc (fragment ctl (lowered b) t.pc))
    (limit : t.pc + (lowered b).size ≤ L) :
    ∃ z, Returned W L P t z p q r n (lowered b).size k width y := by
  obtain ⟨z, pc, running, data, span, time, pre, frame⟩ := path.placed
    (post := fun v => RowAt v r y) out P t rfl live code L limit
  exact ⟨z, pc, running, data, fun i => by rw [data i]; exact bound i,
    span, span.run, time, pre, frame, fun j hj v hv => lay.preserved (frame j hj v hv)⟩

def count (ok : Bool) (m n : ℕ) := ticks m (if ok then n else 0)

theorem count_bound (ok : Bool) (m n : ℕ) : count ok m n ≤ 15 * (1 + m*(n+1)) := by
  apply (rate m _).2.trans
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul_left m (Nat.add_le_add_right (by split <;> omega) 1)) 1)

theorem answer_bits (h : ok = true → Inputs p q w D x s) (ha : bits a ≤ w) :
    Fits (outWidth w n) (answer ok a D x) := by
  cases ok
  · exact fun _ => Nat.zero_le _
  · exact product_bits ha (h rfl).matrixBits (h rfl).vectorBits

theorem raw_placed (lay : Layout W p q r m n) (args : Args p q r m n a ok t.mem)
    (input : ok = true → Inputs p q w D x t.mem) (ha : bits a ≤ w) (hw : 3*w ≤ W.width)
    (live : t.halted = false) (code : At P t.pc (rawProgram t.pc)) (limit : t.pc + 31 ≤ L) :
    ∃ z, Returned W L P t z p q r n 31 (count ok m n) (outWidth w n) (answer ok a D x) ∧
      z.time ≤ t.time + W.unit L * (15 * (1 + m*(n+1))) ∧
      (ok = false → AvoidsInputs P t (count ok m n) p q m n) := by
  obtain ⟨u, path, out⟩ := raw_path lay args input ha hw
  obtain ⟨z, ret⟩ := placed lay path out (answer_bits input ha) live code limit
  refine ⟨z, ret, ret.charged.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (count_bound ok m n)) _), ?_⟩
  rintro rfl
  exact raw_reject_avoids lay args ha hw rfl live code

theorem image_placed (lay : Layout W p q r m n) (args : Args p q r m n a true t.mem)
    (input : Inputs p q w D x t.mem) (hw : 3*w ≤ W.width)
    (live : t.halted = false) (code : At P t.pc (fragment ctl (lowered imageText) t.pc))
    (limit : t.pc + 31 ≤ L) :
    ∃ z, Returned W L P t z p q r n 31 (ticks m n) (sumWidth w n) (D *ᵥ x) := by
  obtain ⟨u, path, out, _⟩ := image_exact lay args input hw
  exact placed lay path out (image_bits input.matrixBits input.vectorBits) live code limit

theorem finish_placed {plan : Plan m n} {reply : Option (Vec n)}
    (lay : Layout W p q r n n) (input : FinishInput p q r w plan reply t.mem)
    (hw : 3*w ≤ W.width) (live : t.halted = false) (code : At P t.pc (decodeProgram t.pc))
    (limit : t.pc + 96 ≤ L) :
    ∃ z k, Returned W L P t z p q r n 96 k (outWidth w n) (plan.finish reply) ∧
      k ≤ decodeTicks n w ∧ z.time ≤ t.time + W.unit L * decodeTicks n w := by
  obtain ⟨u, k, path, cost, out, width⟩ := finish_path lay input hw
  obtain ⟨z, ret⟩ := placed lay path out width live code limit
  exact ⟨z, k, ret, cost, ret.charged.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ cost) _)⟩

#print axioms raw_reject_avoids
#print axioms decode_reject_avoids
#print axioms raw_placed
#print axioms image_placed
#print axioms finish_placed

end CVPRelease.MatVec
