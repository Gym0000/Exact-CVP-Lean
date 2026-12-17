import ExactCVP.ReleaseShearRAMRow

/-! # Identification with cache fields and direct use by the coordinate reader -/

namespace CVPRelease.ShearRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

open CVP.BinaryFiber CVPBase RationalChart
variable {n w : ℕ} {W : Window} {p : Pointers} {x : Row n} {m u : Memory}

theorem Fits.fraction (h : Fits x w) {z : ℤ} (sz : bits z ≤ width n w) :
    Spine.Fits (width n w) (LevelReuse.div z x.divisor) :=
  CenterBits.fits_iff.mpr (ScalarBounds.ratBits_fraction h.pos.ne'
    (LevelReuse.div_eq _ _) sz h.den)

theorem Fits.fields (h : Fits x w) :
    Spine.Fits (width n w) x.offset ∧ ∀ j, Spine.Fits (width n w) (x.coeff j) := by
  refine ⟨h.fraction (h.target.trans (by unfold width; omega)), fun j => ?_⟩
  rw [Row.coeff]
  split
  · exact h.fraction (h.dot j)
  · exact (show Spine.Fits 1 Exact.zero by constructor <;> decide).mono (by unfold width; omega)

/-- The integer part of a cache needed by the program. -/
def fromCache (C : LevelReuse.Cache n) (T : ZM n n) (i : Fin n) : Row n :=
  ⟨i,C.entries i,C.target i,T⟩

/-- Magnitude hypotheses on words actually supplied, with no rational fields. -/
structure Sizes (x : Row n) (w : ℕ) : Prop where
  line : ∀ l, bits (x.L l) ≤ w
  target : bits x.b ≤ w
  matrix : ∀ l j, bits (x.T l j) ≤ w

theorem Sizes.fits (h : Sizes x w) (pos : 0 < x.divisor) : Fits x w :=
  ⟨h.line,h.target,h.matrix,pos⟩

variable {d r a k J vec Y : ℕ} {B : Spec.Basis a (15*d+r)} {t : Fin a → ℚ}
  {M : Maps (15*d) r} {C : LevelReuse.Cache (15*d+r)} {i : Fin (15*d+r)}

/-- The executable specification agrees field for field, including all zeros. -/
theorem cache_words (C : LevelReuse.Cache (15*d+r)) (M : Maps (15*d) r) (J : ℕ)
    (i : Fin (15*d+r)) :
    (fromCache C (Shear.T M J) i).words = LevelReuse.words C M J i := rfl

theorem cache_runs (b : Bounds W p (fromCache C (Shear.T M J) i) w)
    (h : Input p (fromCache C (Shear.T M J) i) m) :
    Runs W text m (ticks (15*d+r) w) (writes p.dst (15*d+r))
      (fun u => WordsAt u p.dst (LevelReuse.words C M J i)) :=
  by
    rw [← cache_words]
    exact runs b h

theorem level_fits (full : LinearIndependent ℚ B.col)
    (sz : Sizes (fromCache (LevelReuse.prepare B t) (Shear.T M J) i) w) :
    Fits (fromCache (LevelReuse.prepare B t) (Shear.T M J) i) w :=
  sz.fits (LevelReuse.scalar M J t full i).1

/-- Linear independence supplies positivity. The machine receives neither
the diagonal product nor a Gram-Schmidt oracle. -/
theorem level_runs (full : LinearIndependent ℚ B.col) (lay : Layout W (15*d+r) p)
    (sz : Sizes (fromCache (LevelReuse.prepare B t) (Shear.T M J) i) w)
    (wide : width (15*d+r) w ≤ W.width)
    (h : Input p (fromCache (LevelReuse.prepare B t) (Shear.T M J) i) m) :
    Runs W text m (ticks (15*d+r) w) (writes p.dst (15*d+r)) (fun u =>
      WordsAt u p.dst (LevelReuse.words (LevelReuse.prepare B t) M J i) ∧
      WordsAt u p.dst (CenterRAM.rowWords (gsCoordinate (levelMatrix B M J) i t)
        (CenterBits.laterRow i (gsCoeff (levelMatrix B M J) i)))) := by
  rw [LevelReuse.words_eq M J t full i]
  have run := cache_runs ⟨lay,level_fits full sz,wide⟩ h
  rw [LevelReuse.words_eq M J t full i] at run
  exact run.result fun _ _ words => ⟨words,words⟩

/-- The coordinate vector and the three descriptors of the existing reader.
The only disjointness needed for this vector is from the destination. -/
structure Reader (W : Window) (dst vec : ℕ) (v : Fin n → ℤ) (m : Memory) : Prop where
  span : Source W vec n dst (rowLen n)
  count : m 248 = (n : ℤ)
  rowPtr : m 249 = (dst : ℤ)
  vecPtr : m 250 = (vec : ℤ)
  values : WordsAt m vec (vw v)

theorem Reader.frame {dst : ℕ} {v : Fin n → ℤ} (d : Reader W dst vec v m)
    (high : 257 < dst) (fr : SameOutside (writes dst n) m u) : Reader W dst vec v u :=
  ⟨d.span, (fr _ (by rw [writes, mem_footprint]; omega)).trans d.count,
    (fr _ (by rw [writes, mem_footprint]; omega)).trans d.rowPtr,
    (fr _ (by rw [writes, mem_footprint]; omega)).trans d.vecPtr,
    d.span.frame (by decide : 76 ≤ 100) fr List.length_ofFn d.values⟩

variable {hk : k ≤ 15*d+r} {j : Fin k} {v : Fin k → ℤ} {y : Fin (15*d+r-k) → ℤ}

theorem level_resident (hk : k ≤ 15*d+r) (full : LinearIndependent ℚ B.col)
    (lay : Layout W (15*d+r) p)
    (sz : Sizes (fromCache (LevelReuse.prepare B t) (Shear.T M J) (j.castLE hk)) w)
    (wide : width (15*d+r) w ≤ W.width)
    (h : Input p (fromCache (LevelReuse.prepare B t) (Shear.T M J) (j.castLE hk)) m)
    (reader : Reader W p.dst vec (ChartBasis.concat (15*d+r) v y) m) :
    Runs W text m (ticks (15*d+r) w) (writes p.dst (15*d+r)) (fun u =>
      CenterRAM.LevelResident u p.dst vec B M J hk t y j v ∧
      WordsAt u p.dst (LevelReuse.words (LevelReuse.prepare B t) M J (j.castLE hk))) := by
  apply (level_runs full lay sz wide h).result
  intro u fr out
  have ready := reader.frame lay.dst fr
  exact ⟨LevelReuse.resident M J t full hk y j v ready.count ready.rowPtr ready.vecPtr
    out.1 ready.values,out.1⟩

/-- No instructions between the row writer and the pre-existing reader. -/
def readText : Text := .seq text CenterRAM.text

theorem read_clean : coinFree (lowered readText) = true :=
  coinFree_seq clean CenterRAM.text_clean

theorem level_fields (full : LinearIndependent ℚ B.col)
    (sz : Sizes (fromCache (LevelReuse.prepare B t) (Shear.T M J) i) w) :
    Spine.Fits (width (15*d+r) w) (gsCoordinate (levelMatrix B M J) i t) ∧
    ∀ l, Spine.Fits (width (15*d+r) w) (CenterBits.laterRow i (gsCoeff (levelMatrix B M J) i) l) := by
  obtain ⟨_,init,row,_⟩ := LevelReuse.scalar M J t full i
  rw [← init, ← row]
  have head (C : LevelReuse.Cache (15*d+r)) :
      (fromCache C (Shear.T M J) i).offset = LevelReuse.initial C M J i := rfl
  have cols (C : LevelReuse.Cache (15*d+r)) :
      (fromCache C (Shear.T M J) i).coeff = LevelReuse.row C M J i := rfl
  rw [← head, ← cols]
  exact (level_fits full sz).fields

/-- The actual composition works for every bounded concatenated vector,
without assuming a reached history or supplying any output field bounds. -/
theorem read_runs (hk : k ≤ 15*d+r) (full : LinearIndependent ℚ B.col)
    (lay : Layout W (15*d+r) p)
    (sz : Sizes (fromCache (LevelReuse.prepare B t) (Shear.T M J) (j.castLE hk)) w)
    (h : Input p (fromCache (LevelReuse.prepare B t) (Shear.T M J) (j.castLE hk)) m)
    (reader : Reader W p.dst vec (ChartBasis.concat (15*d+r) v y) m)
    (integers : ∀ l, bits (ChartBasis.concat (15*d+r) v y l) ≤ Y)
    (wide : CenterRAM.width (15*d+r) (width (15*d+r) w) Y ≤ W.width) :
    let n := 15*d+r
    let H := width n w
    Runs W readText m (ticks n w + CenterRAM.ticks n H Y) (writes p.dst n ∪ CenterRAM.writes)
      (CenterRAM.Output (levelCenter B M J hk t y j v) (CenterRAM.width n H Y)) := by
  have room : width (15*d+r) w ≤ W.width := by
    unfold CenterRAM.width CenterBits.dotGrowth at wide
    omega
  dsimp only [readText]
  apply (level_resident hk full lay sz room h reader).seq
  intro u _ result
  have bounds := level_fields full sz
  rw [CenterBits.levelCenter_dot]
  apply CenterRAM.runs (row := p.dst) (vec := vec) _ result.1
  exact ⟨bounds.1,bounds.2,integers,by have := lay.dst; omega,
    by have := lay.top; unfold rowLen at this; omega,
    fun _ => ⟨by have := reader.span.high; omega,reader.span.top⟩,wide⟩

#print axioms fromCache
#print axioms level_runs
#print axioms level_resident
#print axioms readText
#print axioms read_runs
end CVPRelease.ShearRAM
