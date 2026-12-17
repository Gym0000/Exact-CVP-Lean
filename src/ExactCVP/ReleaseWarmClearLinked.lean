import ExactCVP.ReleaseWarmClearCaches

/-!
# A fixed image through the two Gram cache returns

The smaller clearing image still has its own linear step bound. Here the
two cache calls and all their setup are included in a separate bound.
-/

namespace CVPRelease.WarmClear

open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun RowAt TableAt)
open Spec (Basis fractions rows)
open ActualTags (queries bitLift)

namespace Caches
open WarmTargets (Bases)

def linked : Text := .seq text both
def linkedTicks (m n : ℕ) := ticks m n + bothTicks m n
def linkedWrites (f m n : ℕ) := footprint f m n ∪ bothWrites f m n
def linkedWindow (f m n b : ℕ) : Window :=
  ⟨258, finish f m n, width m n b + (cacheWindow f m n b).width, by decide⟩

theorem linked_clean : coinFree (lowered linked) = true := rfl
theorem linked_size : (lowered linked).size = 648 := rfl

variable {W V : Window} {s u : Memory} {m n b f p : ℕ} {d : Bases}
  {B : Basis m n} {t : Fin m → ℚ} {w : Fin n → Bool} {x : State} {P : Program}

/-- The same path is valid with a larger analysis window. Neither the
duration nor the state is changed in this weakening step. -/
theorem widen {prog : Text} {E : Finset ℕ} {k : ℕ}
    (path : ExactRun W prog s u k E) (hi : W.hi ≤ V.hi) (word : W.width ≤ V.width) :
    ExactRun V prog s u k E := by
  refine ⟨?_, path.frame, path.writes⟩
  intro z hz
  obtain ⟨v, mem, pc, live, spans⟩ := path.steps z hz
  refine ⟨v, mem, pc, live, fun Q running here L endp => ?_⟩
  have h := spans Q running here L endp
  have addr : addressBits (max W.hi L) ≤ addressBits (max V.hi L) :=
    Nat.size_le_size (max_le_max hi le_rfl)
  have we : (W.env L).width ≤ (V.env L).width :=
    Nat.add_le_add_right (Nat.add_le_add word addr) _
  have cost : W.unit L ≤ V.unit L :=
    Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ addr) _)
      (Nat.pow_le_pow_left (Nat.add_le_add_right we _) _)
  exact ⟨h.run, h.prefix.mono hi we, h.time.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ cost) _)⟩

theorem cleared_keep (fr : SameOutside (bothWrites f m n) s u)
    (low : 257 < p) (sep : scaleAt p m n < limit f m n) (c : Cleared p B t s) :
    Cleared p B t u := by
  have hs : 257 < scoreBase p m n := by unfold scoreBase; omega
  have hg : 257 < gramBase p m n := by unfold gramBase; omega
  have hd : 257 < scaleAt p m n := by unfold scaleAt; omega
  have source := keep_source fr hg sep c
  refine ⟨fun i => ?_, fun i => ?_, source.2, source.1⟩
  · have lt := i.isLt.trans_eq (DenomRAM.after_length B t)
    unfold scaleAt gramBase scoreBase at sep
    exact (keep_old fr _ (by omega) (by omega)).trans (c.fields i)
  · unfold scaleAt gramBase at sep
    exact (keep_old fr _ (by omega) (by omega)).trans (c.integers i)

structure Complete (d : Bases) (f : ℕ) (B : Basis m n) (t : Fin m → ℚ)
    (w : Fin n → Bool) (u : Memory) : Prop where
  left : Cleared (leftBase f n) B (queries B t w).1 u
  right : Cleared (rightBase f m n) B (queries B t w).2 u
  first : CacheRAM.Materialized (leftCache f m n) (LevelReuse.prepare B (queries B t w).1) u
  second : CacheRAM.Materialized (rightCache f m n) (LevelReuse.prepare B (queries B t w).2) u
  next : u 213 = (finish f m n : ℤ)
  shift : RowAt u f (bitLift w)
  observe_eq : observe u f m n = (queries B t w, bitLift w)
  input : WarmTargets.Inputs u d B t w
  normalizedL : WarmTargets.ArrayAt u d.left (queries B t w).1
  normalizedR : WarmTargets.ArrayAt u d.right (queries B t w).2

theorem complete_of_return (place : WarmTargets.Layout W d m n) (alloc : W.hi ≤ f)
    (out : Result d f b B t w s) (fr : SameOutside (bothWrites f m n) s u)
    (post : Done s f B t w u) : Complete d f B t w u := by
  have low := (save_room place).trans_le alloc
  have left : 257 < leftBase f n := low.trans_le (Nat.le_add_right ..)
  have right : 257 < rightBase f m n := by rw [rightBase, after_eq]; omega
  have endp := limit_eq f m n
  have eq (i : ℕ) (lo : 257 < i) (lt : i < W.hi) := post.saved i lo (by omega)
  have h := out.warm
  have tp := place.tape.low
  have te := place.tape.high
  exact ⟨cleared_keep fr left (left_end ..) out.left, cleared_keep fr right (right_end ..) out.right,
    post.left, post.right, post.next, post.shift, post.read,
    ⟨h.input.matrix.keep (fun i l r => eq i (place.matrix.low.trans_le l) (r.trans_le place.matrix.high)),
     h.input.target.keep (fun i l r => eq i (place.target.low.trans_le l) (r.trans_le place.target.high)),
     fun i => (eq _ (by omega) (by omega)).trans (h.input.tape i)⟩,
    h.left.keep (fun i l r => eq i (place.left.low.trans_le l) (r.trans_le place.left.high)),
    h.right.keep (fun i l r => eq i (place.right.low.trans_le l) (r.trans_le place.right.high))⟩

theorem linked_exact (place : WarmTargets.Layout W d m n) (alloc : W.hi ≤ f)
    (h : WarmTargets.Result d b B t w s) (fields : ∀ i j, WarmTargets.Fits b (B i j))
    (height : s 209 = (m : ℤ)) (free : s 213 = (f : ℤ)) (rank : LinearIndependent ℚ B.col) :
    ∃ u, ExactRun (linkedWindow f m n b) linked s u (linkedTicks m n) (linkedWrites f m n) ∧
      Complete d f B t w u := by
  obtain ⟨v, first, out⟩ := warm_clear_exact place alloc h fields height free
  obtain ⟨u, second, post⟩ := both_exact ((save_room place).trans_le alloc) out fields rank
  have top : (window f m n b).hi ≤ (linkedWindow f m n b).hi := by
    change limit f m n ≤ finish f m n
    unfold finish rightCache leftCache
    omega
  have head := widen first top (Nat.le_add_right ..)
  have tail := widen (V := linkedWindow f m n b) second le_rfl (Nat.le_add_left ..)
  exact ⟨u, (head.enlarge Finset.subset_union_left).seq (tail.enlarge Finset.subset_union_right),
    complete_of_return place alloc out second.frame post⟩

theorem linked_runs (place : WarmTargets.Layout W d m n) (alloc : W.hi ≤ f)
    (h : WarmTargets.Result d b B t w s) (fields : ∀ i j, WarmTargets.Fits b (B i j))
    (height : s 209 = (m : ℤ)) (free : s 213 = (f : ℤ)) (rank : LinearIndependent ℚ B.col) :
    Runs (linkedWindow f m n b) linked s (linkedTicks m n) (linkedWrites f m n)
      (Complete d f B t w) := by
  obtain ⟨_, path, post⟩ := linked_exact place alloc h fields height free rank
  exact path.runs post

theorem linked_placed (place : WarmTargets.Layout W d m n) (alloc : W.hi ≤ f)
    (h : WarmTargets.Result d b B t w x.mem) (fields : ∀ i j, WarmTargets.Fits b (B i j))
    (height : x.mem 209 = (m : ℤ)) (free : x.mem 213 = (f : ℤ)) (rank : LinearIndependent ℚ B.col)
    (live : x.halted = false) (here : At P x.pc (TapeRAM.image linked x.pc)) :
    ∃ y, CacheRAM.Charged (linkedWindow f m n b) P x y linked 648 (linkedTicks m n)
        (linkedWrites f m n) (Complete d f B t w) ∧
      DenomRAM.Billed P x y (linkedTicks m n) ∧
      ∀ fuel, run P (linkedTicks m n+fuel) x = run P fuel y := by
  obtain ⟨_, path, post⟩ := linked_exact place alloc h fields height free rank
  obtain ⟨y, ret⟩ := CacheRAM.charge path post linked_size live here
  exact ⟨y, ret, QueryRAM.billed path linked_clean live here ret.deterministic ret.live,
    fun _ => by rw [LinftySVP.Algorithm.run_add, ret.deterministic, PMF.pure_bind]⟩

#print axioms linked
#print axioms linkedTicks
#print axioms linked_exact
#print axioms linked_runs
#print axioms linked_placed

end Caches
end CVPRelease.WarmClear
