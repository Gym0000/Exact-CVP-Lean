import ExactCVP.ReleaseEmitPairsRun

/-!
# Exact input and output order

Erasing direct instructions from the placed trace leaves a forward list
of accesses indexed only by actual occurrences and actual coordinates.
The address and payload of each indirect operation are retained.
-/

namespace CVPRelease.EmitPairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVP.IntegerAveraging Chronology
open Edge (Log Observed ExactRun loopLog)
open Chunks (Access blockLog indirect)

variable {u n : ℕ}

theorem forward_loop {f : Fin n → Log} {g : Fin n → List Access}
    (step : ∀ k, (f k).filterMap id = g (forward k)) :
    (loopLog f n le_rfl).filterMap id = (List.finRange n).flatMap g := by
  suffices aux : ∀ j (hj : j ≤ n), (loopLog f j hj).filterMap id =
      ((List.finRange n).drop (n-j)).flatMap g by simpa using aux n le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    have stop : (List.finRange n).drop n = [] := List.drop_eq_nil_of_le (by simp)
    simp [loopLog, stop]
  | succ j ih =>
    intro hj
    have inRange : n-(j+1) < (List.finRange n).length := by simp; omega
    have index : (List.finRange n)[n-(j+1)] = forward ⟨j,hj⟩ := by
      apply Fin.ext
      simp [forward]
    rw [List.drop_eq_getElem_cons inRange, index, List.flatMap_cons, loopLog]
    simp only [List.filterMap_append, List.filterMap_cons, id_eq, List.filterMap_nil, List.nil_append,
      show n-(j+1)+1 = n-j by omega]
    exact congrArg₂ List.append (step _) (ih _)

def coordinateIO (a b c : ℕ) (x y : Vec n) (j : Fin n) : List Access :=
  [.read (a+j.val) (x j), .read (b+j.val) (y j), .write (c+j.val) (midpoint x y j)]

theorem row_order (a b c : ℕ) (x y : Vec n) :
    (rowLog a b c x y).filterMap id = (List.finRange n).flatMap (coordinateIO a b c x y) :=
  forward_loop (f := columnLog a b c x y) (fun _ => rfl)

def hitIO (p : Bases) (X : Fin u → Vec n) (R : Fin u → ℕ) (D i : ℕ)
    (t : Hit u) : List Access :=
  [.read (p.hits+3*i) t.1.val, .read (p.hits+3*i+1) t.2.1.val,
   .read (p.hits+3*i+2) t.2.2.val, .read (p.r+t.1.val) (R t.1),
   .write (p.outR+i) (route R D t)] ++
    (List.finRange n).flatMap (coordinateIO (p.x+t.2.1.val*n) (p.x+t.2.2.val*n)
      (p.outX+i*n) (X t.2.1) (X t.2.2))

theorem hit_order (p : Bases) (X : Fin u → Vec n) (R : Fin u → ℕ) (D i : ℕ)
    (t : Hit u) : (hitLog p X R D i t).filterMap id = hitIO p X R D i t := by
  simp only [hitLog, List.filterMap_append, row_order]
  rfl

theorem schedule_order (p : Bases) (X : Fin u → Vec n) (R : Fin u → ℕ)
    (hs : List (Hit u)) (D : ℕ) :
    (schedule p X R hs D).filterMap id =
      (List.finRange hs.length).flatMap (fun i => hitIO p X R D i.val (hs.get i)) := by
  rw [schedule, List.filterMap_append]
  exact forward_loop (f := bodyLog p X R hs D) (g := fun i => hitIO p X R D i.val (hs.get i))
    (fun _ => hit_order ..)

private theorem flat_length {α β : Type} (l : List α) (f : α → List β) (k : ℕ)
    (len : ∀ a, (f a).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih => simp [len, ih, Nat.succ_mul, Nat.add_comm]

theorem indirect_count (p : Bases) (X : Fin u → Vec n) (R : Fin u → ℕ)
    (hs : List (Hit u)) (D : ℕ) :
    ((schedule p X R hs D).filterMap id).length = hs.length * (5 + n*3) := by
  rw [schedule_order, flat_length _ _ (5+n*3), List.length_finRange]
  intro i
  rw [hitIO, List.length_append, flat_length _ _ 3 (fun _ => rfl), List.length_finRange]
  rfl

#print axioms schedule_order
#print axioms indirect_count

end CVPRelease.EmitPairs
