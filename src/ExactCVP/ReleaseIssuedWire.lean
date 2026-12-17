import ExactCVP.ReleaseIssuedStart

/-! # From integer matrices to a live call in the same host -/

namespace CVPRelease.Issued

open LinftySVP.Algorithm (Memory Program State WellFormed run)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis svpBits)
open MatVec (Mat)

open QueryRAM (count width capacity wireTicks wireWrites wireText inputBits)
open Guest (Clean)
open LinftySVP.Layered.Main.Impl.Kit (Steps)

variable {m n b q r p w l k : ℕ} {a e : ℤ} {X : Mat m n} {D : Mat n n}
  {A Q : Basis m n} {H S : Program} {s u v : State}

/-- The input tables can coincide. The field buffer is disjoint from both.
All three intervals have exclusive upper ends at or below the wire. -/
structure Layout (b q r p m n : ℕ) : Prop where
  leftHigh : 256 < b
  rightHigh : 256 < q
  fieldHigh : 257 < r
  leftEnd : b + m*n ≤ p
  rightEnd : q + n*n ≤ p
  fieldEnd : r + count m n ≤ p
  leftFree : Disjoint (rg b (m*n)) (rg r (count m n))
  rightFree : Disjoint (rg q (n*n)) (rg r (count m n))

/-- Initial data only. Scratch registers and old field words are arbitrary. -/
structure Entry (b q r p : ℕ) (e a : ℤ) (X : Mat m n) (D : Mat n n) (z : Memory) : Prop where
  input : QueryRAM.Input b q r e X D z
  dest : z 204 = (p : ℤ)
  factor : z 222 = a
  matrix : z 226 = (q : ℤ)
  clean : Clean p z

def wireWindow (p m n w : ℕ) :=
  DenomRAM.window (p + capacity m n w) (width m n w)

namespace Layout
variable (h : Layout b q r p m n)
include h

theorem high : 258 ≤ p :=
  h.fieldHigh.trans_le ((Nat.le_add_right ..).trans h.fieldEnd)

theorem query : QueryRAM.Layout (wireWindow p m n w) b q r m n :=
  ⟨h.leftHigh, h.rightHigh, by have := h.fieldHigh; omega,
    h.leftEnd.trans (Nat.le_add_right ..), h.rightEnd.trans (Nat.le_add_right ..),
    h.fieldEnd.trans (Nat.le_add_right ..), h.leftFree, h.rightFree⟩

theorem encoder : OutStream.Layout (wireWindow p m n w) false r p (count m n) (width m n w) :=
  ⟨h.fieldHigh, h.high, h.fieldEnd.trans (Nat.le_add_right ..), le_rfl,
    apart_disjoint (.inl h.fieldEnd)⟩

/-- Clean storage starts at the actual end of the stream even if its
static reservation was much larger. -/
theorem tail_clean {z z' : Memory} (clean : Clean p z)
    (fr : SameOutside (wireWrites r p m n l) z z') : Clean (out p l) z' := by
  intro i hi
  have := h.high
  have := h.fieldEnd
  unfold out at hi
  exact (fr _ (by rw [QueryRAM.wire_mem]; omega)).trans (clean _ (by omega))

theorem ports {z z' : Memory} (entry : Entry b q r p e a X D z)
    (fr : SameOutside (wireWrites r p m n l) z z') (len : z' p = (l : ℤ))
    (fit : n ≤ l) : Ports p q n l a z' := by
  have reg := QueryRAM.wire_decoder (by have := h.fieldHigh; omega : 256 < r) h.high fr
  have base : z' 204 = z 204 := by
    have := h.fieldHigh
    have := h.high
    exact fr 204 (by rw [QueryRAM.wire_mem]; omega)
  exact ⟨h.high, (Nat.le_add_right ..).trans h.rightEnd, fit, base.trans entry.dest, len,
    (reg 231 (by decide) (by decide)).trans entry.input.args.cols,
    (reg 222 (by decide) (by decide)).trans entry.factor,
    (reg 226 (by decide) (by decide)).trans entry.matrix⟩

end Layout

/-- Keep the location-independent step certificate at the very same
count as the placed and billed wire. This also permits prefix composition
with a second text whose operand widths have a different bound. -/
theorem place_wire {post : Memory → Prop} {E : Finset ℕ} {j : ℕ}
    {W : LinftySVP.Layered.Main.Window} (path : Runs W wireText s.mem j E post)
    (live : s.halted = false) (site : At H s.pc (QueryRAM.wireCode s.pc)) :
    ∃ u k, QueryRAM.Returned W H s u wireText k j E ∧
      Steps W wireText s.mem u.mem k ∧ post u.mem := by
  obtain ⟨z,k,steps,le,ok,fr,pre⟩ := path
  obtain ⟨u,mem,pc,alive,sp⟩ := steps s rfl
  subst z
  have spans := sp H live site
  have ret := spans u.pc pc.ge
  have ex : Edge.ExactRun W wireText s.mem u.mem k E := ⟨steps,fr,pre⟩
  refine ⟨u,k,⟨pc,alive live,le,ret.run,
    QueryRAM.billed ex QueryRAM.wire_clean live site ret.run (alive live),
    spans,pre,pre H s rfl live site,fr,?_⟩,steps,ok⟩
  rw [QueryRAM.charge_eq]
  exact ret.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _)

/-- A deterministic build with explicit intermediate states. The length,
bounds and placement all refer to the same encoded matrix. -/
structure Built (H S : Program) (s u v : State) (k p q r w : ℕ) (a : ℤ) (Q : Basis m n) : Prop where
  wire : QueryRAM.Returned (wireWindow p m n w) H s u wireText k (wireTicks m n w)
    (wireWrites r p m n (svpBits Q).length)
  steps : Steps (wireWindow p m n w) wireText s.mem u.mem k
  encoded : QueryRAM.Encoded r p w Q u.mem
  prolog : QueryRAM.Returned (setupWindow p (svpBits Q).length a) H u v prologue 12 12 changes
  desc : Descriptors p q n (svpBits Q).length a v.mem
  ready : Decode.Start (frontier p (svpBits Q).length) p (out p (svpBits Q).length)
    (dst p (svpBits Q).length) n v (svpBits Q)
  site : Guest.Placed H v.pc (Decode.code v.pc S)
  tailClean : Clean (out p (svpBits Q).length) v.mem

theorem build (lay : Layout b q r p m n) (entry : Entry b q r p e a X D s.mem)
    (pos : 0 < e) (rep : QueryRAM.Represents X e A) (hn : 0 < n)
    (fit : n ≤ (svpBits (Rect.computeQuery A D)).length)
    (live : s.halted = false) (well : WellFormed s) (pl : At H s.pc (program s.pc S)) :
    ∃ u v k, Built H S s u v k p q r (inputBits e X D) a (Rect.computeQuery A D) := by
  obtain ⟨first,mid,last⟩ := parts pl
  obtain ⟨u,k,wire,steps,enc⟩ := place_wire (QueryRAM.wire_run (lay.query (w := inputBits e X D))
    entry.input rep (QueryRAM.inputBounds pos X D) le_rfl entry.dest lay.encoder) live first
  have pc : u.pc = s.pc+125 := wire.pc
  have ports := lay.ports entry wire.frame enc.source.header fit
  have clean := lay.tail_clean entry.clean wire.frame
  rw [← pc] at mid
  obtain ⟨v,pro,desc,ready⟩ := start ports hn enc.source
    (fun i hi => clean i (by unfold frontier dst at hi; omega))
    wire.live (wire.well well) mid
  have pc' : v.pc = s.pc+137 := by rw [pro.pc, size, pc]
  rw [← pc'] at last
  refine ⟨u,v,k,wire,steps,enc,pro,desc,ready,last,?_⟩
  intro i hi
  have := lay.high
  exact (setup_frame pro.frame i (by unfold out at hi; omega)).trans (clean i hi)

namespace Built
variable (h : Built H S s u v k p q r w a Q)
include h

theorem pc : v.pc = s.pc+137 := by rw [h.prolog.pc, size, h.wire.pc, QueryRAM.wire_size]

theorem law : run H (k+12) s = PMF.pure v := (h.wire.resume 12).trans h.prolog.law

theorem frame :
    SameOutside (wireWrites r p m n (svpBits Q).length ∪ changes) s.mem v.mem :=
  h.wire.frame.union_trans h.prolog.frame

theorem prefix_frame {j : ℕ} {z : State} (hj : j ≤ k+12) (hz : z ∈ (run H j s).support) :
    SameOutside (wireWrites r p m n (svpBits Q).length ∪ changes) s.mem z.mem := by
  by_cases hk : j ≤ k
  · exact (h.wire.frame_at hk hz).mono Finset.subset_union_left
  rw [← Nat.add_sub_of_le (by omega : k ≤ j), h.wire.resume] at hz
  exact h.wire.frame.union_trans (h.prolog.frame_at (by omega : j-k ≤ 12) hz)

end Built

#print axioms build
#print axioms Built.prefix_frame

end CVPRelease.Issued
