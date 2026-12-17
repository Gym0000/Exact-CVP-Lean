import ExactCVP.ReleaseWriterCode
import RSA.RAM.Lib.Build.Trace

/-!
# Exact instruction counts and tagged slices

The library trace keeps the instruction count visible until the final
conversion to `Compose.Runs`. This lets us account for transfers exactly.
-/

namespace CVPRelease.Writer

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.RAM.Lib.Build (Trace)
open Pilot.B

variable {w : Window} {m u v : Memory} {E : Finset ℕ} {r : Fin 256} {body : Text}
  {i j : ℕ}

theorem block_trace (ops : Ops) (safe : safeBlock w ops m) (dest : writesIn E ops m) :
    Trace w E (block ops) m (evalBlock ops m) ops.length :=
  ⟨Steps.block ops safe, evalBlock_frame dest, prefixIn_block ops safe dest⟩

theorem loop_done (room : ctl < w.hi) (ctrl : ctl ∈ E)
    (off : ¬0 < m r.val) (word : bits (m r.val) ≤ (w.env 0).width) :
    Trace w E (.whilePos r body) m (m.update ctl 1) 3 :=
  ⟨Steps.whileDone off room word, (SameOutside.refl E m).update ctrl 1,
    prefixIn_whileDone off ctrl⟩

theorem loop_more (room : ctl < w.hi) (ctrl : ctl ∈ E)
    (on : 0 < m r.val) (word : bits (m r.val) ≤ (w.env 0).width)
    (one : Trace w E body m u i)
    (rest : Trace w E (.whilePos r body) (u.update ctl 1) v j) :
    Trace w E (.whilePos r body) m v (1+i+2+j) :=
  ⟨Steps.whileMore on room word one.steps rest.steps,
   (one.frame.update ctrl 1).trans rest.frame,
   prefixIn_whileMore on ctrl one.steps one.writes rest.writes⟩

theorem tagged_congr {p : ℕ} {xs : List Bool} (h : Tagged m p xs)
    (keep : ∀ a, p ≤ a → a < p + xs.length → u a = m a) : Tagged u p xs := by
  intro l
  exact (keep _ (by omega) (by omega)).trans (h l)

theorem tagged_nil (m : Memory) (p : ℕ) : Tagged m p [] := fun i => Fin.elim0 i

theorem tagged_cons {p : ℕ} {x : Bool} {xs : List Bool}
    (head : m p = tag x) (tail : Tagged m (p+1) xs) : Tagged m p (x :: xs) := by
  rintro ⟨l, hl⟩
  cases l with
  | zero => exact head
  | succ l =>
    have lt : l < xs.length := Nat.lt_of_succ_lt_succ hl
    simpa only [Fin.val_mk, List.get_eq_getElem, List.getElem_cons_succ,
      Nat.add_assoc, Nat.add_comm 1] using tail ⟨l, lt⟩

theorem tagged_single {p : ℕ} {x : Bool} (h : m p = tag x) : Tagged m p [x] :=
  tagged_cons h (tagged_nil _ _)

theorem tagged_append {p : ℕ} {xs ys : List Bool}
    (left : Tagged m p xs) (right : Tagged m (p + xs.length) ys) : Tagged m p (xs ++ ys) := by
  rintro ⟨l, hl⟩
  rw [List.length_append] at hl
  by_cases early : l < xs.length
  · simpa only [Fin.val_mk, List.get_eq_getElem, List.getElem_append_left early]
      using left ⟨l, early⟩
  · have late := Nat.le_of_not_lt early
    have idx : p + xs.length + (l - xs.length) = p + l := by omega
    simpa only [Fin.val_mk, List.get_eq_getElem, List.getElem_append_right late, idx]
      using right ⟨l - xs.length, by omega⟩

theorem word_one (w : Window) : bits (1 : ℤ) ≤ (w.env 0).width := by
  change 1 ≤ _
  simp [Window.env]

theorem word_two (w : Window) : bits (2 : ℤ) ≤ (w.env 0).width := by
  change 2 ≤ _
  simp [Window.env]

theorem word_tag (w : Window) (b : Bool) : bits (tag b) ≤ (w.env 0).width := by
  cases b
  · exact word_one w
  · exact word_two w

theorem word_neg (z : ℤ) : bits (-z) = bits z := by
  simp [bits, FasterSVP.RAM.bits]

theorem word_abs (z : ℤ) : bits (z.natAbs : ℤ) = bits z := rfl

theorem div_bit (b : Bool) (n : ℕ) :
    (Nat.bit b n : ℤ) / 2 = (n : ℤ) := by
  cases b <;> simp [Nat.bit]
  omega

theorem mod_bit (b : Bool) (n : ℕ) :
    (Nat.bit b n : ℤ) % 2 + 1 = tag b := by
  cases b <;> simp [Nat.bit, tag]

end CVPRelease.Writer
