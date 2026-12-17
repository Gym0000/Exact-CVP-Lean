import ExactCVP.ReleaseNetFront
import ExactCVP.ReleaseResidueRAM
import ExactCVP.ReleaseKernelRAM

/-!
# From the flat movement tape to a physical change matrix

The three genuine host fragments agree on the resident ABI. The active
bin bit in 220 and the final request bit in 227 are distinct. In
particular an exhausted residue attempt still reaches the pivot test.
-/
namespace CVPRelease.MovePlan
open LinftySVP.Algorithm (Memory bits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main
open RSA.RAM.Lib.Compose
open NetFront (resPtr modulus residueBlock multiplier)

variable {n H d p q r : ℕ} {W : Window} {x : NetTape.Tape n H}
    {s u v : Memory} {A : Spec.Basis d n}

def active : Text := .seq ResidueRAM.residueText KernelRAM.code

def dispatch : Text := .ifPos ⟨220,by decide⟩ active KernelRAM.reject

def text : Text := .seq NetFront.frontText dispatch

def changeWrites (r q n : ℕ) := ResidueRAM.writes r n ∪ KernelRAM.writes q n
def writes (r q n : ℕ) := NetFront.writes ∪ changeWrites r q n

def afterTicks (n H : ℕ) := ResidueRAM.budget n H + KernelRAM.ticks n (H+17)
def ticks (n H : ℕ) := NetFront.budget H + (afterTicks n H + 4)

def width (n H : ℕ) := n*(H+17) + 3*(H+17) + 2

/-- The order allows address generation by simple increments. -/
structure Layout (W : Window) (p r q n H : ℕ) : Prop where
  high : 257 < p
  tags : p + NetTape.length n H ≤ r
  words : r+n ≤ q
  matrix : q+n*n ≤ W.hi
  room : width n H ≤ W.width

theorem Layout.front (l : Layout W p r q n H) : NetFront.Bounds W p n H := by
  rcases l with ⟨hi,a,b,c,d⟩
  unfold width at d
  exact ⟨by omega, NetFront.high_away (by omega), by omega, by omega⟩

theorem Layout.digits (l : Layout W p r q n H) : ResidueRAM.Bounds W n H (resPtr p H) r := by
  rcases l with ⟨hi,a,b,c,d⟩
  unfold width at d
  have endTape : resPtr p H + n*(H+17) ≤ r := by
    unfold NetTape.length Residue.budget at a
    unfold resPtr NetFront.modPtr
    omega
  exact ⟨ResidueRAM.Layout.of_high (by unfold resPtr NetFront.modPtr; omega)
    (by omega) (.inl endTape),by omega,by omega,by omega⟩

theorem Layout.kernel (l : Layout W p r q n H) : KernelRAM.Layout W r q n := by
  rcases l with ⟨hi,a,b,c,_⟩
  exact ⟨by omega,by omega,by omega,c,apart_disjoint (.inl b)⟩

structure Entry (s : Memory) (p r q : ℕ) (x : NetTape.Tape n H) : Prop
    extends NetFront.Entry s p x where
  out : s 225 = r
  mat : s 226 = q

def Output (A : Spec.Basis d n) (q : ℕ) (u : Memory) : NetTape.Plan d n → Prop
  | .padding => u 220 = 0 ∧ u 227 = 0
  | .rejected => u 220 = 1 ∧ u 227 = 0
  | .ask c => u 220 = 1 ∧ u 227 = 1 ∧ u 222 = c.multiplier ∧ LinftySVP.Layered.Main.Impl.ReduceBasis.Columns.Stored u q c.change ∧
      c.query = Rect.computeQuery A c.change

theorem active_run (l : Layout W p r q n H) (start : NetFront.Result p x s)
    (out : s 225 = (r:ℤ)) (mat : s 226 = (q:ℤ)) (ok : s 220 = 1)
    (A : Spec.Basis d n) :
    Runs W active s (afterTicks n H) (changeWrites r q n)
      (fun z => Output A q z (NetTape.prepare A H x)) := by
  have a := start.good (start.active_iff.mp ok)
  have pos := (start.active_values ok).2.2.1
  have size := (start.ranges ok).2.2.2.2.1
  rw [a.modulus,Int.toNat_natCast] at pos size
  have raw : ResidueRAM.Entry s (modulus x) (resPtr p H) r (residueBlock x) :=
    ⟨start.rank,start.height,a.modulus,start.residue,out,Draw.tagged_ofFn_iff.mpr start.resident⟩
  apply (ResidueRAM.residue_runs pos (Nat.size_le.mp size) l.digits raw).seq
  intro u frame digits
  have lay := l.kernel
  have hi := lay.srcHigh
  have hold (a : ℕ) (lo : 210 ≤ a) (up : a ≤ 226) : u a = s a :=
    frame _ (by rw [ResidueRAM.mem_writes]; omega)
  let z := Residue.paddedDraw n (modulus x) H 1 (residueBlock x)
  have entry : KernelRAM.Input r q z u :=
    ⟨digits.count,digits.modulus,digits.target,(hold 226 (by decide) (by decide)).trans mat,
      digits.cells⟩
  have width : 3*(modulus x).size+2 ≤ W.width := by have := l.room; unfold MovePlan.width at this; omega
  have cap : 24*n*n+9*n+30*(modulus x).size+39 ≤ KernelRAM.ticks n (H+17) := by
    rw [KernelRAM.ticks_eq]; omega
  apply (KernelRAM.convert A pos lay entry width).mono (Finset.Subset.refl _) cap
  intro v fr accepted
  have saved := (lay.preserved fr).1
  have flag : v 220 = 1 := (saved 220 (by decide) (by decide) (by decide)).trans
    ((hold 220 (by decide) (by decide)).trans ok)
  have sign : v 222 = multiplier x := (saved 222 (by decide) (by decide) (by decide)).trans
    ((hold 222 (by decide) (by decide)).trans a.multiplier)
  rw [← start.prepare A,NetFront.continuation,ite_eq_left ok,a.modulus,a.multiplier,
    Int.toNat_natCast,start.block.2.2.2,NetTape.request]
  change KernelRAM.Result q u A z v at accepted
  unfold KernelRAM.Result at accepted
  cases h : Rect.prepare A z with
  | none =>
    rw [h] at accepted
    exact ⟨flag,accepted.1⟩
  | some e =>
    obtain ⟨D,Q⟩ := e
    rw [h] at accepted
    have eq : Q = Rect.computeQuery A D := by
      unfold Rect.prepare at h
      split at h
      · contradiction
      obtain ⟨_,_,same⟩ := Option.map_eq_some_iff.mp h
      cases same
      rfl
    exact ⟨flag,accepted.1,sign,accepted.2.1,eq⟩

end CVPRelease.MovePlan
