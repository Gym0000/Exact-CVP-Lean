import ExactCVP.ReleaseMiddleLoop
import ExactCVP.ReleaseChronologyOrder

/-! The exact table contents and a sharper bound on the number of triples.
Each fresh store either creates a waiting home or closes one. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Middle

open Chronology
open Slots (Exact)

variable {w : Window} {u n k j : ℕ} {p : Bases} {m v : Memory}
    {a : Layout u} {side : Fin u → Bool} {s : Bank u} {hs : List (Hit u)}
    {i x y : Fin u} {b : Bool}

theorem arrive_lane (c : First u) (b d : Bool) (i : Fin u) :
    lane (c.arrive b i).1 d =
      match lane c d with
      | some j => some j
      | none => if b = d then some i else none := by
  obtain ⟨l,r⟩ := c
  cases b <;> cases d <;> cases l <;> cases r <;> rfl

/-- Logical first occurrence at a physical home, in ID order. -/
def earliest (a : Layout u) (side : Fin u → Bool) (x : Fin u) (b : Bool) :=
  (List.finRange u).find? fun i => decide (a.addr i = x ∧ side i = b)

theorem finish_lane (a : Layout u) (side : Fin u → Bool) (s : Bank u)
    (is : List (Fin u)) (x : Fin u) (b : Bool) :
    lane (finish a side s is x) b =
      match lane (s x) b with
      | some j => some j
      | none => is.find? fun i => decide (a.addr i = x ∧ side i = b) := by
  induction is generalizing s with
  | nil => cases h : lane (s x) b <;> simp [finish, h]
  | cons i is ih =>
    rw [finish, ih, List.find?_cons]
    by_cases addr : a.addr i = x
    · subst x
      simp only [midStep, Function.update_self, arrive_lane]
      cases lane (s (a.addr i)) b <;> by_cases eq : side i = b <;> simp [eq]
    · simp [midStep, Function.update_of_ne (Ne.symm addr), addr]

def finalBank (a : Layout u) (side : Fin u → Bool) :=
  finish a side (fun _ => .blank) (List.finRange u)

theorem final_lane (a : Layout u) (side : Fin u → Bool) (x : Fin u) (b : Bool) :
    lane (finalBank a side x) b = earliest a side x b := by
  rw [finalBank, finish_lane]
  cases b <;> rfl

def waiting (c : First u) : ℕ :=
  match c.left, c.right with
  | none, some _ | some _, none => 1
  | _, _ => 0

def pending (s : Bank u) : ℕ := ∑ x, waiting (s x)

theorem pending_update (s : Bank u) (x : Fin u) (c : First u) :
    pending (Function.update s x c) + waiting (s x) = pending s + waiting c := by
  have eq : ∑ y ∈ Finset.univ.erase x, waiting (Function.update s x c y) =
      ∑ y ∈ Finset.univ.erase x, waiting (s y) := by
    apply Finset.sum_congr rfl
    intro y hy
    rw [Function.update_of_ne (Finset.mem_erase.mp hy).1]
  unfold pending
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), eq, Function.update_self,
    ← Finset.add_sum_erase Finset.univ (fun y => waiting (s y)) (Finset.mem_univ x)]
  omega

theorem balance_step (c : First u) (b : Bool) (i : Fin u) :
    waiting (c.arrive b i).1 + 2*(c.arrive b i).2.length = waiting c + fresh (lane c b) := by
  obtain ⟨l,r⟩ := c
  cases b <;> cases l <;> cases r <;> rfl

theorem balance_scan (a : Layout u) (side : Fin u → Bool) (s : Bank u) (is : List (Fin u)) :
    pending (finish a side s is) + 2*(midScan a side s is).out.length =
      pending s + freshCount a side s is := by
  induction is generalizing s with
  | nil => simp [midScan, Report.zero, finish, freshCount]
  | cons i is ih =>
    let t := midStep a side s i
    have step : pending t.1 + 2*t.2.length =
        pending s + fresh (lane (s (a.addr i)) (side i)) := by
      have eq := pending_update s (a.addr i) ((s (a.addr i)).arrive (side i) i).1
      have h := balance_step (s (a.addr i)) (side i) i
      simp only [t, midStep]
      omega
    have tail := ih t.1
    simp only [finish, midScan, Report.step, List.length_append, freshCount]
    change pending (finish a side t.1 is) + 2*(t.2.length + (midScan a side t.1 is).out.length) =
      pending s + (fresh (lane (s (a.addr i)) (side i)) + freshCount a side t.1 is)
    omega

def stores (a : Layout u) (side : Fin u → Bool) : ℕ :=
  freshCount a side (fun _ => .blank) (List.finRange u)

theorem stores_eq (a : Layout u) (side : Fin u → Bool) :
    stores a side = pending (finalBank a side) + 2*(middlePass a side).out.length := by
  have init : pending (u := u) (fun _ => .blank) = 0 := by
    simp [pending, waiting, First.blank]
  have h := balance_scan a side (fun _ => .blank) (List.finRange u)
  rw [init, Nat.zero_add] at h
  exact h.symm

theorem stores_le (a : Layout u) (side : Fin u → Bool) : stores a side ≤ u :=
  (fresh_le _ _ _ _).trans List.length_finRange.le

theorem twice_hits_le (a : Layout u) (side : Fin u → Bool) :
    2*(middlePass a side).out.length ≤ u := by
  have := stores_eq a side
  have := stores_le a side
  omega

end CVPRelease.Middle
