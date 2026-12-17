import ExactCVP.ReleaseMatrixDrawRun

open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm (Memory State Program run run_add bits addressBits)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber

namespace CVPRelease.MatrixDraw

/-- Row-major inverse of the front end decoder, including empty rectangles. -/
def encode {r c : ℕ} (M : Maps r c) (k : Fin (r*c)) : Bool :=
  if hi : k.val/c < r then
    if hj : k.val%c < c then decide ((M ⟨k.val/c,hi⟩ ⟨k.val%c,hj⟩).val = 1)
    else false
  else false

theorem encode_eq {r c : ℕ} (M : Maps r c) (k : Fin (r*c)) :
    encode M k = decide ((M k.divNat k.modNat).val = 1) := by
  have hi : k.val/c < r := k.divNat.isLt
  have hj : k.val%c < c := k.modNat.isLt
  unfold encode
  split
  · rfl
  · contradiction

theorem bit_value (x : Fin 2) : Front.bit (decide (x.val = 1)) = x := by
  fin_cases x <;> rfl

theorem decode_encode {r c : ℕ} (M : Maps r c) :
    Front.readMatrix r c (encode M) = M := by
  ext i j
  have eq : ((Front.position i j).divNat,(Front.position i j).modNat) = (i,j) :=
    finProdFinEquiv.symm_apply_apply (i,j)
  rw [Front.readMatrix,encode_eq]
  rw [(Prod.mk.inj eq).1,(Prod.mk.inj eq).2]
  exact bit_value (M i j)

theorem encode_decode (r c : ℕ) (b : Front.Bits (r*c)) :
    encode (Front.readMatrix r c b) = b :=
  (Front.readMatrix_bijective r c).injective (decode_encode _)

/-- Read the actual untagged words through the pointer returned in 105. -/
def readWords (d m : ℕ) (v : ℕ → ℤ) : Maps (15*d) m :=
  fun i k => Front.bit (decide (v ((v 105).toNat+i.val*m+k.val) = 1))

def readMatrix (d m : ℕ) (s : State) := readWords d m s.mem

/-- All four arrays and the binary matrix read from the raw region. -/
structure Snapshot (d m : ℕ) where
  M : Maps (15*d) m
  tags : Fin (15*d*m) → ℤ
  square : Fin (15*d+m) → Fin (15*d+m) → ℤ
  diag : Fin (15*d+m) → ℤ
  raw : Fin (15*d) → Fin m → ℤ

/-- This observation uses the returned descriptors. None of the integer
arrays is reconstructed from the other observations. -/
def snapshot (d m : ℕ) (v : ℕ → ℤ) : Snapshot d m :=
  ⟨readWords d m v,
   fun i => v ((v 117).toNat+i.val),
   fun i k => v ((v 118).toNat+i.val*(15*d+m)+k.val),
   fun i => v ((v 119).toNat+i.val),
   fun i k => v ((v 105).toNat+i.val*m+k.val)⟩

def readback (d m : ℕ) (s : State) := snapshot d m s.mem

def material (d m j : ℕ) (M : Maps (15*d) m) : Snapshot d m :=
  ⟨M,fun i => Pilot.B.tag (encode M i),Shear.T M (j+1),
   fun i => Shear.T M (j+1) i i,fun i k => (M i k).val⟩

theorem material_injective (d m j : ℕ) : Function.Injective (material d m j) :=
  fun _ _ eq => congrArg Snapshot.M eq

/-- Memory postcondition indexed by the single uniform matrix. -/
structure Resident (a : Params) (M : a.Matrix) (v : Memory) : Prop where
  pointers : Pointers a v
  tags : TapeRAM.Resident v a.p (encode M)
  matrix : Edge.TableAt v a.square (Shear.T M (a.j+1))
  diagonal : Edge.RowAt v a.diag (fun i => Shear.T M (a.j+1) i i)
  raw : ∀ (i : Fin a.rows) (k : Fin a.m), v (a.raw+i.val*a.m+k.val) = ((M i k).val : ℤ)

variable {a : Params} {M : a.Matrix} {s : State} {v : Memory}

theorem Output.resident (h : Output a (encode M) v) : Resident a M v := by
  have eq : (a.request (encode M)).M = M := decode_encode M
  refine ⟨h.pointers,h.input.read,?_,?_,?_⟩
  · exact eq ▸ (show Edge.TableAt v a.square
      (Shear.T (a.request (encode M)).M (a.j+1)) from h.arrays.matrix)
  · exact eq ▸ (show Edge.RowAt v a.diag (fun i =>
      Shear.T (a.request (encode M)).M (a.j+1) i i) from h.arrays.diagonal)
  · intro i k
    exact (h.arrays.binary i k).trans (congrArg (fun X : a.Matrix => ((X i k).val : ℤ)) eq)

namespace Resident
variable (h : Resident a M s.mem)
include h

theorem read : readMatrix a.d a.m s = M := by
  ext i k
  change Front.bit (decide (s.mem ((s.mem 105).toNat+i.val*a.m+k.val) = 1)) = _
  rw [h.pointers.matrix,Int.toNat_natCast,h.raw]
  exact (show ∀ x : Fin 2, Front.bit (decide ((x.val : ℤ) = 1)) = x from by
    intro x; fin_cases x <;> rfl) (M i k)

theorem tape : Draw.observe a.p a.area s = encode M := by
  funext i
  rw [Draw.observe,h.tags i]
  cases encode M i <;> decide

theorem joint : readback a.d a.m s = material a.d a.m a.j M := by
  unfold readback snapshot material
  rw [show readWords a.d a.m s.mem = M from h.read,h.pointers.tape,h.pointers.shear,h.pointers.diagonal,h.pointers.matrix]
  simp only [Int.toNat_natCast]
  congr 1
  · exact funext h.tags
  · exact funext fun i => funext (h.matrix i)
  · exact funext h.diagonal
  · exact funext fun i => funext (h.raw i)

theorem binary (i : Fin a.rows) (k : Fin a.m) :
    s.mem (a.raw+i.val*a.m+k.val) = 0 ∨ s.mem (a.raw+i.val*a.m+k.val) = 1 := by
  rw [h.raw]
  exact (show ∀ x : Fin 2, (x.val : ℤ) = 0 ∨ (x.val : ℤ) = 1 from by
    intro x; have := x.isLt; omega) (M i k)

/-- The three copies of the sampled digit agree at their physical offsets. -/
theorem copies (i : Fin a.rows) (k : Fin a.m) :
    s.mem (a.p+i.val*a.m+k.val) = s.mem (a.raw+i.val*a.m+k.val)+1 ∧
    s.mem (a.square+i.val*a.n+(a.rows+k.val)) = s.mem (a.raw+i.val*a.m+k.val) := by
  rw [h.raw]
  constructor
  · have pos : (Front.position i k).val = i.val*a.m+k.val := by
      change k.val+a.m*i.val = _
      rw [Nat.mul_comm,Nat.add_comm]
    rw [Nat.add_assoc,← pos,h.tags]
    have digit := (a.request (encode M)).digit_eq i k
    change Pilot.B.tag (encode M (Front.position i k)) - 1 =
      ((Front.readMatrix a.rows a.m (encode M) i k).val : ℤ) at digit
    rw [decode_encode] at digit
    omega
  · exact (h.matrix (i.castAdd a.m) (k.natAdd a.rows)).trans
      (Shear.T_left_right M (a.j+1) i k)

end Resident

end CVPRelease.MatrixDraw
