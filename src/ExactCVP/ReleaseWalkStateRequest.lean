import ExactCVP.ReleaseWalkStateABI

/-!
# Reading the pending query from the block interface

Each entry can be computed from the encoded tables and the request alone.
In particular, the high bits use division by word 242. The generator does
not need to reconstruct a level or interpret a pending search tree.
-/

namespace CVPRelease.WalkState

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm (Memory)

variable {N P h r base dst D l goal : ℕ} {test : ℤ} {m : Memory}
  {hN : 0 < N} {x : Block N} {s : State}

/-- One entry of an encoded square divided by the resident power of two. -/
def shifted (m : ℕ → ℤ) (base : ℕ) (i j : Fin N) : ℤ :=
  m (base + i.val*(m 210).toNat + j.val) / m 242

/-- Extensional specification of the pending tables. The type parameters
fix the ranges of the indices. All numerical fields come from memory. -/
def requested (hN : 0 < N) (P : ℕ) (m : ℕ → ℤ) : Walk.Query P :=
  let base := (m 212).toNat
  let n := (m 210).toNat
  let hash := hashEdges (N := N) (m 211).toNat (m 214) (m 215)
  instanceOf P hN (hash fun i j => shifted m base i j - m 243)
    (hash (shifted m (base+n*n))) (hash (shifted m (base+n*n+n*n))) (m 244)

theorem shifted_eq {p : ℕ} {a : Fin N → Fin N → ℕ}
    (dim : m 210 = (N : ℤ)) (pow : m 242 = Int.pow 2 l)
    (table : CVPRelease.Edge.TableAt m p (fun i j => (a i j : ℤ))) (i j : Fin N) :
    shifted m p i j = ((a i j >>> l : ℕ) : ℤ) := by
  rw [shifted, dim, Int.toNat_natCast, table i j, pow, Nat.shiftRight_eq_div_pow,
    Int.natCast_ediv, Int.natCast_pow]
  rfl

/-- A standalone identity at the `BlockABI.Request` boundary. -/
theorem requested_eq (hN : 0 < N) (enc : BlockABI.Encoded m base x)
    (req : BlockABI.Request m N P base dst D r l goal test) :
    requested hN P m = input hN x P D r l goal test := by
  have ab : (fun i j => shifted m base i j - m 243) = firstEdge x l goal := by
    funext i j
    rw [shifted_eq req.dim req.shift enc.1, req.goal]
    rfl
  have bc : shifted m (base+N*N) = secondEdge x l :=
    funext fun i => funext fun j => shifted_eq req.dim req.shift enc.2.1 i j
  have ca : shifted m (base+N*N+N*N) = thirdEdge x l :=
    funext fun i => funext fun j => shifted_eq req.dim req.shift enc.2.2 i j
  simp only [requested, req.source, req.side, req.dim, req.denom, req.multiplier,
    req.test, Int.toNat_natCast, ab, bc, ca]
  rfl

theorem State.At.requested_eq (a : s.At h P m) (hs : State.Valid h s)
    (hN : 0 < N) (params : Fixed m N P base dst h r) (enc : BlockABI.Encoded m base x) :
    requested hN P m = s.query hN x P h r :=
  WalkState.requested_eq hN enc (a.request hs params)

/-- Exact local refinement in terms of the memory-only call and return
functions. Each reply memory need only encode this cursor and the bit. -/
theorem Rep.request {q : Walk.Query P} {f : Bool → Plan N P}
    (z : Rep hN x h r s (.call q f)) (a : s.At h P m)
    (params : Fixed m N P base dst h r) (enc : BlockABI.Encoded m base x) :
    s.phase = .ask ∧ q = requested hN P m ∧
      ∀ (b : Bool) (u : Memory), s.At h P u → u 229 = Verdict.word b →
        Rep hN x h r (dispatch u) (f b) := by
  obtain ⟨live, eq, next⟩ := z.call
  refine ⟨live, eq.trans (a.requested_eq z.valid hN params enc).symm, ?_⟩
  intro b u atU bit
  rw [atU.dispatch bit]
  exact next b

#print axioms shifted
#print axioms requested
#print axioms requested_eq
#print axioms Rep.request

end CVPRelease.WalkState
