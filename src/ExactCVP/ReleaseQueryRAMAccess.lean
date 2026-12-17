import ExactCVP.ReleaseQueryRAMStride

/-! # The two effective reads on each inner iteration -/

namespace CVPRelease.QueryRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun FitsTable TableAt)
open MatVec (Mat Vec)
open Spec (Basis)
open scoped Matrix
open LinftySVP.Algorithm.Structured.Named.Op (lower)

variable {W : Window} {s u : Memory} {m n p q r w k : ℕ} {e : ℤ}
  {X : Mat m n} {D : Mat n n} {A : Basis m n}

open Edge (Observed)
open Chunks (blockLog indirect)
variable {x y : Vec n}

structure Scan (p q : ℕ) (x y : Vec n) (k : ℕ) (s : Memory) : Prop where
  src : Sources p q x y s
  live : Edge.Live s k (MatVec.partialDot x y k)

theorem Scan.control (h : Scan p q x y k s) (lay : Stride W p q n) :
    Scan p q x y k (s.update ctl 1) := by
  refine ⟨h.src.keep lay ((SameOutside.refl Edge.edgeWrites s).update (by decide) 1), ?_⟩
  constructor <;> simp [show ctl = 256 from rfl, Finsupp.update_apply, h.live.one,
    h.live.count, h.live.acc]

/-- One entry per instruction, including the arithmetic and address operations
that issue no indirect access. Here q includes the selected column offset. -/
def accesses (p q : ℕ) (x y : Vec n) (i : Fin n) : Edge.Log :=
  [none, none, none, none, some (.read (p+i.val) (x i)),
    some (.read (q+i.val*n) (y i)), none, none]

def dotLog (p q : ℕ) (x y : Vec n) : Edge.Log :=
  Edge.loopLog (accesses p q x y) n le_rfl

theorem dotLog_length (p q : ℕ) (x y : Vec n) :
    (dotLog p q x y).length = dotTicks n :=
  Edge.loopLog_length (ticks := 8) (fun _ => rfl) n le_rfl

theorem access_round (i : Fin n) (lay : Stride W p q n) (h : Scan p q x y (i.val+1) s)
    (hx : Edge.Fits w x) (hy : Edge.Fits w y) (hw : MatVec.sumWidth w n ≤ (W.env 0).width) :
    (∃ u, ExactRun W dotBody s u 8 Edge.edgeWrites ∧ Scan p q x y i.val u) ∧
      Observed dotBody s (accesses p q x y i) := by
  have ww : w ≤ (W.env 0).width := by unfold MatVec.sumWidth at hw; omega
  have room := lay.leftHigh.trans_le ((Nat.le_add_right ..).trans lay.leftEnd)
  obtain ⟨t, load, live, left, right⟩ := stride_exact i lay h.src h.live
    ((hx i).trans ww) ((hy i).trans ww)
  constructor
  · obtain ⟨u, mac, next⟩ := MatVec.mac_exact room live left right (hx i) (hy i)
      ((MatVec.partial_bits hx hy _).trans hw) ((Nat.le_add_right ..).trans hw)
    have path := load.seq mac
    refine ⟨u, path, h.src.keep lay path.frame, ?_⟩
    rw [MatVec.partial_step]
    exact next
  · have reads : Observed (block strideOps) s [none,none,none,none,
        some (.read (p+i.val) (x i)),some (.read (q+i.val*n) (y i))] := by
      apply Observed.ops _ (by simp [strideOps,lower])
      have lp := lay.leftHigh
      have lq := lay.rightHigh
      have xp : ((p : ℤ)+i.val).toNat = p+i.val := by omega
      have yq : ((q : ℤ)+i.val*n).toNat = q+i.val*n := by
        rw [← Nat.cast_mul, ← Nat.cast_add, Int.toNat_natCast]
      have p21 : p+i.val ≠ 21 := by omega
      have p23 : p+i.val ≠ 23 := by omega
      have p24 : p+i.val ≠ 24 := by omega
      have q21 : q+i.val*n ≠ 21 := by omega
      have q23 : q+i.val*n ≠ 23 := by omega
      have q24 : q+i.val*n ≠ 24 := by omega
      simp [strideOps,blockLog,lower,instruction,eval,indirect,Finsupp.update_apply,
        h.live.one,h.live.count,h.src.left,h.src.right,h.src.stride,xp,yq,
        p21,p23,p24,q21,q23,q24,h.src.xs i,h.src.ys i]
    have mac : Observed (block MatVec.macOps) t [none,none] :=
      Observed.ops _ (by simp [MatVec.macOps,lower]) rfl
    exact reads.seq load rfl mac

/-- The observation applies at any PC. The read values come from the
actual entry arrays, with no transpose buffer or indirect stores. -/
theorem dot_accesses (lay : Stride W p q n) (src : Sources p q x y s)
    (start : Edge.Live s n 0) (hx : Edge.Fits w x) (hy : Edge.Fits w y)
    (hw : MatVec.sumWidth w n ≤ (W.env 0).width) :
    Observed dotText s (dotLog p q x y) := by
  have init : Scan p q x y n s := ⟨src, by rw [MatVec.partial_start]; exact start⟩
  exact Observed.countdown (reg := 21) (I := Scan p q x y)
    (f := accesses p q x y) (ticks := 8) (fun _ => rfl)
    (fun _ _ h => h.live.count) (fun _ _ h => h.control lay)
    (fun j _ hj h => (access_round ⟨j,hj⟩ lay h hx hy hw).1)
    (fun i _ h => (access_round i lay h hx hy hw).2) init

#print axioms dot_accesses

end CVPRelease.QueryRAM
