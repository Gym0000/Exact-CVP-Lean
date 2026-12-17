import ExactCVP.ReleasePivotMachine

/-!
# Preparing the C5 ports from coefficients in actual order

Registers 50, 51, 52 and 53 initially hold the original length, the vector
destination, the matrix destination and the source pointer. Scan the source
backwards. Skip zeroes until the first nonzero, then copy every entry.
Register 55 counts the copied entries and becomes the new rank.
-/

namespace CVPRelease.Pivot
namespace Scan

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis (addressWidth)
open LinftySVP.Layered.Main.Impl.ReduceBasis.Completion (Layout)
open RSA.RAM.Lib

def setup : Ops :=
  [.const ⟨55,by decide⟩ 0, .const ⟨56,by decide⟩ 1,
   .add ⟨54,by decide⟩ ⟨50,by decide⟩ ⟨55,by decide⟩]

def probe : Ops :=
  [.sub ⟨54,by decide⟩ ⟨54,by decide⟩ ⟨56,by decide⟩,
   .add ⟨57,by decide⟩ ⟨53,by decide⟩ ⟨54,by decide⟩,
   .load ⟨58,by decide⟩ ⟨57,by decide⟩,
   .mul ⟨59,by decide⟩ ⟨58,by decide⟩ ⟨58,by decide⟩]

def emit : Ops :=
  [.add ⟨57,by decide⟩ ⟨51,by decide⟩ ⟨55,by decide⟩,
   .store ⟨57,by decide⟩ ⟨58,by decide⟩,
   .add ⟨55,by decide⟩ ⟨55,by decide⟩ ⟨56,by decide⟩]

/-- Distinct tests keep the guard width at most the larger of the counter
width and the width of the square. -/
def select : Text := .ifPos ⟨55,by decide⟩ (block emit)
  (.ifPos ⟨59,by decide⟩ (block emit) .skip)

def body : Text := .seq (block probe) select

def loop : Text := .whilePos ⟨54,by decide⟩ body

def finish : Ops :=
  [.sub ⟨50,by decide⟩ ⟨55,by decide⟩ ⟨55,by decide⟩,
   .add ⟨50,by decide⟩ ⟨50,by decide⟩ ⟨55,by decide⟩]

def code : Text := .seq (block setup) (.seq loop (block finish))

/-- The preparatory scan and the original, unchanged C5 returning text. -/
def program : Text := .seq code C5Text.code

/-- Write set of setup and the loop. The input ports survive until `finish`. -/
def area (q a : ℕ) : Finset ℕ :=
  insert ctl (Finset.Icc 54 59 ∪ Finset.Ico q (q+a))

variable {w : Window} {n : ℕ} {p : ℕ} {z : Fin n → ℤ} {l : Layout w (active z)}
    {m : LinftySVP.Algorithm.Memory}

/-- The source can be anywhere above the bank before the two C5 buffers.
No condition is imposed on destination words or temporary registers. -/
structure Loaded (l : Layout w (active z)) (p : ℕ) (m : LinftySVP.Algorithm.Memory) : Prop where
  above : 257 < p
  sep : p + n ≤ l.vec
  rank : m 50 = n
  vec : m 51 = l.vec
  mat : m 52 = l.mat
  ptr : m 53 = p
  entry : ∀ i : Fin n, m (p + i.val) = z i

theorem Loaded.keep {u : LinftySVP.Algorithm.Memory} (h : Loaded l p m)
    (same : SameOutside (area l.vec (active z)) m u) : Loaded l p u := by
  have large := h.above
  have sep := h.sep
  have keep (i : ℕ) (hi : i ≤ 53) := same i (by simp [area, show ctl = 256 from rfl]; omega)
  exact ⟨large,sep,(keep 50 (by decide)).trans h.rank,(keep 51 (by decide)).trans h.vec,
    (keep 52 (by decide)).trans h.mat,(keep 53 le_rfl).trans h.ptr,
    fun i => (same _ (by simp [area, show ctl = 256 from rfl]; omega)).trans (h.entry i)⟩

theorem Loaded.room (h : Loaded l p m) : n ≤ w.hi := by
  have := l.separate
  have := l.room
  have := h.sep
  omega

/-- At counter `k` exactly the active entries at original indices at least
`k` have already been copied, in decreasing index order. -/
structure Cursor (l : Layout w (active z)) (p k : ℕ) (s : LinftySVP.Algorithm.Memory) : Prop where
  loaded : Loaded l p s
  counter : s 54 = k
  used : s 55 = (active z - k : ℕ)
  one : s 56 = 1
  written : ∀ i : Fin (active z), i.val < active z - k → s (l.vec+i.val) = input z i

theorem Cursor.stable {k : ℕ} (h : Cursor l p k m) : Cursor l p k (m.update ctl 1) := by
  have keep := (SameOutside.refl (area l.vec (active z)) m).update
    (show ctl ∈ area l.vec (active z) by simp [area]) 1
  have above := l.above
  refine ⟨h.loaded.keep keep,?_,?_,?_,?_⟩
  · simpa [Finsupp.update_apply,show ctl = 256 from rfl] using h.counter
  · simpa [Finsupp.update_apply,show ctl = 256 from rfl] using h.used
  · simpa [Finsupp.update_apply,show ctl = 256 from rfl] using h.one
  · intro i hi
    simpa (disch := omega) [Finsupp.update_apply,show ctl = 256 from rfl,ite_eq_right]
      using h.written i hi

/-- The two register tests implement exactly the desired support cutoff. -/
theorem select_iff (i : Fin n) :
    (0 < ((active z - (i.val+1) : ℕ) : ℤ) ∨ 0 < z i * z i) ↔ i.val < active z := by
  constructor
  · rintro (h | h)
    · omega
    · apply (active_le_iff z _).mp le_rfl i
      intro e
      simp [e] at h
  · intro hi
    by_cases early : i.val+1 < active z
    · left
      omega
    · have eq : active z = i.val + 1 := by omega
      right
      simpa [pow_two] using sq_pos_of_ne_zero ((active_eq_succ_iff z i).mp eq).1

theorem input_at_offset (i : Fin n) (hi : i.val < active z)
    (j : Fin (active z)) (hj : j.val = active z - (i.val+1)) : input z j = z i := by
  rw [input_apply]
  apply congrArg z
  apply Fin.ext
  rw [Fin.val_castLE, GS.oldOrder_val]
  omega

#print axioms setup
#print axioms probe
#print axioms emit
#print axioms select
#print axioms body
#print axioms loop
#print axioms finish
#print axioms code
#print axioms program
#print axioms select_iff
#print axioms input_at_offset

end Scan
end CVPRelease.Pivot
