import ExactCVP.EmitBucket
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

namespace Emit

/-- Exactly the buckets starting at `c` that still have to be scanned. -/
def remaining {u : ℕ} (f g : Fin u → ℕ) (c n : ℕ) :=
  (List.range' c n).flatMap fun d => (ids f d).product (ids g d)

def scans {u : ℕ} (f : Fin u → ℕ) (c n : ℕ) :=
  ((List.range' c n).map fun d => (ids f d).length).sum

theorem remaining_succ {u : ℕ} (f g : Fin u → ℕ) (c n : ℕ) :
    remaining f g c (n+1) = (ids f c).product (ids g c) ++ remaining f g (c+1) n := by
  simp only [remaining, List.range'_succ, List.flatMap_cons]

theorem scans_succ {u : ℕ} (f : Fin u → ℕ) (c n : ℕ) :
    scans f c (n+1) = (ids f c).length + scans f (c+1) n := by
  simp only [scans, List.range'_succ, List.map_cons, List.sum_cons]

def loopCode : Text := .whilePos r[29] bucketCode

/-- A failed test costs three steps. Each visited bucket costs eighteen
additional steps plus the scans of the left indices and the actual pairs. -/
theorem loop_run {w : Window} {m : Memory} {u h j C c p n : ℕ} {f g : Fin u → ℕ}
    (high : 256 < h) (sep : h+C+C+u ≤ j) (stopAt : j+C+C+u ≤ p)
    (endAt : p+2*(remaining f g c n).length ≤ w.hi) (rem : c+n = C)
    (dst : m 20 = (p : ℤ)) (count : m 29 = (n : ℤ))
    (idx : m 30 = (c : ℤ)) (tabs : Tables m h j C f g) :
    Runs w loopCode m (18*n + 11*scans f c n + 10*(remaining f g c n).length + 3)
      (area 31 p (remaining f g c n).length) (Written p (remaining f g c n)) := by
  induction n generalizing m c p with
  | zero =>
    have empty : remaining f g c 0 = [] := by simp [remaining]
    have noScan : scans f c 0 = 0 := by simp [scans]
    rw [empty, noScan]
    exact stop (test := r[29]) (body := bucketCode) (by omega) (by simpa using count) dst
  | succ n ih =>
    rw [remaining_succ, List.length_append] at endAt
    rw [remaining_succ, scans_succ]
    have bucket := bucket_run (w := w) (f := f) (g := g) high sep stopAt
      (by omega) rem dst count idx tabs
    apply more (test := r[29])
      (j := 18*n + 11*scans f (c+1) n + 10*(remaining f g (c+1) n).length + 3)
      (by decide) (by omega) (by omega) count (by omega) (by omega)
      (by rw [List.length_append]; omega) bucket
    intro z fr done regs
    apply ih (by omega) (by omega) (by omega)
    · simpa [Finsupp.update_apply, show (20 : ℕ) ≠ ctl by decide] using done.1
    · simpa [Finsupp.update_apply, show (29 : ℕ) ≠ ctl by decide] using regs.1
    · simpa [Finsupp.update_apply, show (30 : ℕ) ≠ ctl by decide] using regs.2
    · exact tables_frame tabs high sep stopAt fr

end Emit
end Pilot.B
