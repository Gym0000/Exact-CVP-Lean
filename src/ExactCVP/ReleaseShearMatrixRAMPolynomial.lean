import ExactCVP.ReleaseShearMatrixRAMKey

/-! # Explicit polynomial bounds and a compact layout -/

namespace CVPRelease.ShearMatrixRAM

open CVP.BinaryFiber CVP.CircleKeys
open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun Observed Log)
open Chunks (Access Follows indirect blockLog)

open LinftySVP.Algorithm (space)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open ScalarBounds (size_mul size_add)

variable {a : Request} {P : Program} {s z : State} {w : ℕ}

structure PointerBits (a : Request) (w : ℕ) : Prop where
  src : a.src.size ≤ w
  mat : a.mat.size ≤ w
  diag : a.diag.size ≤ w
  lift : a.lift.size ≤ w

theorem max_size {x y h : ℕ} (hx : x.size ≤ h) (hy : y.size ≤ h) :
    (max x y).size ≤ h := by
  rcases le_total x y with le|le
  · rwa [max_eq_right le]
  · rwa [max_eq_left le]

theorem PointerBits.limit_bound (h : PointerBits a w) :
    addressBits (limit a) ≤ w+2*a.n+1 := by
  have hn := Setup.size_self a.n
  have sq : a.cells.size ≤ 2*a.n := (size_mul hn hn).trans (by omega)
  have rect := (Nat.size_le_size a.area_le).trans sq
  have seg {p n : ℕ} (hp : p.size ≤ w) (hl : n.size ≤ 2*a.n) :
      (p+n).size ≤ w+2*a.n+1 :=
    size_add (hp.trans (Nat.le_add_right ..)) (hl.trans (Nat.le_add_left ..))
  exact max_size (max_size (seg h.src rect) (seg h.mat sq))
    (max_size (seg h.diag (hn.trans (by omega))) (seg h.lift rect))

def magnitude (n J w : ℕ) := J+w+2*n+19
def spaceBudget (n J w : ℕ) :=
  (21+2*n*n+n)*(w+2*n+1 + 2*magnitude n J w + 2)
def timeBudget (n J w pcBits : ℕ) :=
  let A := w+2*n+1+pcBits
  (1 + 3*A + Nat.pow (J+16+A+3) 2)*budget n J

theorem PointerBits.envelope (h : PointerBits a w) :
    ((window a).env 0).width ≤ magnitude a.n a.J w := by
  have := h.limit_bound
  simp only [Window.env,window,Nat.max_zero,Request.width,magnitude]
  omega

theorem capacity_le (a : Request) : capacity a ≤ 21+2*a.n*a.n+a.n := by
  have := a.area_le
  rw [Nat.mul_assoc]
  unfold capacity Request.cells at *
  omega

theorem PointerBits.extra (h : PointerBits a w) :
    ShearRAM.extra (window a) (capacity a) ≤ spaceBudget a.n a.J w := by
  have hi : addressBits (window a).hi ≤ w+2*a.n+1 := h.limit_bound
  have := h.envelope
  exact Nat.mul_le_mul (capacity_le a) (by omega)

theorem PointerBits.price (h : PointerBits a w) (pc : ℕ) :
    charge a (addressBits (max (limit a) (pc+73))) ≤ timeBudget a.n a.J w (addressBits (pc+73)) := by
  have le : addressBits (max (limit a) (pc+73)) ≤ w+2*a.n+1+addressBits (pc+73) :=
    max_size (h.limit_bound.trans (Nat.le_add_right ..)) (Nat.le_add_left ..)
  exact Nat.mul_le_mul_right _ (Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) _))

theorem Execution.polynomial (e : Execution a P s z) (h : PointerBits a w) :
    PrefixBounds P s (ticks a) (limit a) (magnitude a.n a.J w) ∧
    (∀ j ≤ ticks a, ∀ v ∈ (run P j s).support, ∀ p,
      v.mem p = s.mem p ∨ bits (v.mem p) ≤ 2*magnitude a.n a.J w+1) ∧
    z.time ≤ s.time + timeBudget a.n a.J w (addressBits (s.pc+73)) ∧
    z.peak ≤ max s.peak (space s.mem + spaceBudget a.n a.J w) := by
  refine ⟨e.data.operands.mono le_rfl h.envelope, ?_,
    e.time.trans (Nat.add_le_add_left (h.price s.pc) _),
    e.peak.trans (max_le_max le_rfl (Nat.add_le_add_left h.extra _))⟩
  intro j hj v hv p
  have := h.envelope
  exact (e.data.changed j hj v hv p).imp_right (fun _ => by omega)

/-- Compact order is tags, square, diagonal and binary lift.
The first address can be moved to any high base. -/
def packed (d m J base : ℕ) (tape : Front.Bits (15*d*m)) : Request :=
  let n := 15*d+m
  let p := base+15*d*m
  ⟨d,m,J,base,p,p+n*n,p+n*n+n,tape⟩

theorem packed_layout (d m J b : ℕ) (t : Front.Bits (15*d*m)) (high : 256 < b) :
    Layout (packed d m J b t) (window (packed d m J b t)) := by
  let a := packed d m J b t
  have p : a.mat = a.src+a.area := rfl
  have q : a.diag = a.mat+a.cells := rfl
  have r : a.lift = a.diag+a.n := rfl
  have lo : 256 < a.src := high
  change Layout a (window a)
  refine ⟨lo,by omega,by omega,by omega,(le_max_left ..).trans (le_max_left ..),
    (le_max_right ..).trans (le_max_left ..),(le_max_left ..).trans (le_max_right ..),
    (le_max_right ..).trans (le_max_right ..),?_,?_,?_,?_,le_rfl⟩
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    simp only [buffers, Finset.mem_union, mem_rg] at hi hj
    omega
  · exact apart_disjoint (.inl q.ge)
  · exact apart_disjoint (.inl (by omega))
  · exact apart_disjoint (.inl r.ge)

theorem packed_limit (d m J b : ℕ) (t : Front.Bits (15*d*m)) :
    let a := packed d m J b t
    limit a = b + 2*a.area + a.cells + a.n := by
  intro a
  have p : a.mat = b+a.area := rfl
  have q : a.diag = a.mat+a.cells := rfl
  have r : a.lift = a.diag+a.n := rfl
  have lo : a.src = b := rfl
  unfold limit
  omega

theorem packed_bits (d m J : ℕ) (t : Front.Bits (15*d*m)) :
    let a := packed d m J 258 t
    PointerBits a (12+5*a.n) := by
  intro a
  have p : a.mat = 258+a.area := rfl
  have q : a.diag = a.mat+a.cells := rfl
  have r : a.lift = a.diag+a.n := rfl
  have b : a.src = 258 := rfl
  have base : Nat.size 258 = 9 := by decide
  have hn := Setup.size_self a.n
  have sq : a.cells.size ≤ 2*a.n := (size_mul hn hn).trans (by omega)
  have rect := (Nat.size_le_size a.area_le).trans sq
  have pm : a.mat.size ≤ 9+2*a.n+1 := by
    rw [p]
    exact size_add (by omega) (by omega)
  have pd : a.diag.size ≤ 9+2*a.n+1+1 := by
    rw [q]
    exact size_add pm (by omega)
  have pl : a.lift.size ≤ 9+2*a.n+1+1+1 := by
    rw [r]
    exact size_add pd (by omega)
  exact ⟨by rw [b]; omega,by omega,by omega,by omega⟩

end CVPRelease.ShearMatrixRAM

