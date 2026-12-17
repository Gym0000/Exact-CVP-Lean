import ExactCVP.ReleaseAppendRootsPrepare

/-!
# Forest layout and induction invariant

A tree packages its source and its own quota. Only the vector dimension
is shared. Input arrays may overlap across trees. They all precede a
common lower bound on writable workspace, which may be reused at once.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.AppendRoots
open CVP.IntegerAveraging
open LayerInit (Source Valid)
open EmitPairs (Trace forward)
open Edge (Log ExactRun loopLog)
open Chunks (Access blockLog indirect)

namespace Forest

open PeelRAM (answer firstFree)

/-- Indexing by the common stride avoids any casting of coefficient rows. -/
inductive Tree : ℕ → Type where
  | mk (a : Source) (B : ℕ) : Tree a.n

variable {n base floor p stop j : ℕ} {m v : Mem} {a : Source} {B : ℕ}

def Tree.source : Tree n → Source
  | .mk a _ => a

def Tree.quota : Tree n → ℕ
  | .mk _ B => B

def Tree.header (t : Tree n) := description t.source t.quota

noncomputable def Tree.roots : Tree n → List (Vec n)
  | .mk a B => answer a B

noncomputable def roots (ts : List (Tree n)) := (ts.map Tree.roots).flatten

theorem roots_cons (t : Tree n) (ts : List (Tree n)) :
    roots (t::ts) = t.roots ++ roots ts := rfl

theorem roots_length (ts : List (Tree n)) :
    (roots ts).length ≤ (ts.map Tree.quota).sum := by
  induction ts with
  | nil => exact le_rfl
  | cons t ts ih =>
    rw [roots_cons,List.length_append,List.map_cons,List.sum_cons]
    cases t with
    | mk a B => exact Nat.add_le_add (PeelRAM.answer_le a B) ih

/-- The actual end stays fixed while the consumed prefix grows. -/
noncomputable def finish (base : ℕ) (xs : List (Vec n)) (ts : List (Tree n)) :=
  cursor base (xs ++ roots ts)

theorem finish_cons (base : ℕ) (xs : List (Vec n)) (t : Tree n) (ts : List (Tree n)) :
    finish base xs (t::ts) = finish base (xs++t.roots) ts := by
  rw [finish,finish,roots_cons,List.append_assoc]

theorem cursor_le (base : ℕ) (xs : List (Vec n)) (ts : List (Tree n)) :
    cursor base xs ≤ finish base xs ts := by
  rw [finish,cursor_append]
  exact Nat.le_add_right ..

/-- A per-source, purely geometric condition. -/
structure Region (floor stop : ℕ) (a : Source) : Prop where
  valid : Valid a
  high : 258 ≤ a.p
  starts : floor ≤ a.p
  below : Below a stop
  ends : ∀ q ∈ RouteKeysRAM.sources a.table, q < floor

structure Layout (floor base : ℕ) (xs : List (Vec n)) (ts : List (Tree n)) : Prop where
  bound : finish base xs ts ≤ floor
  regions : ∀ t ∈ ts, Region floor (finish base xs ts) t.source

theorem Layout.from_quota {xs : List (Vec n)} {ts : List (Tree n)}
    (bound : cursor base xs + (ts.map Tree.quota).sum*n ≤ floor)
    (regions : ∀ t ∈ ts, Region floor (cursor base xs + (ts.map Tree.quota).sum*n) t.source) :
    Layout floor base xs ts := by
  have le : finish base xs ts ≤ cursor base xs + (ts.map Tree.quota).sum*n := by
    rw [finish,cursor_append]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (roots_length ts)) _
  refine ⟨le.trans bound,?_⟩
  intro t ht
  have r := regions t ht
  exact ⟨r.valid,r.high,r.starts,r.below.mono le,r.ends⟩

theorem Layout.tail {xs : List (Vec n)} {ts : List (Tree n)} {t : Tree n}
    (h : Layout floor base xs (t::ts)) : Layout floor base (xs++t.roots) ts := by
  constructor
  · rw [← finish_cons]; exact h.bound
  · rw [← finish_cons]
    exact fun u hu => h.regions u (List.mem_cons_of_mem t hu)

theorem Layout.head {xs : List (Vec a.n)} {ts : List (Tree a.n)}
    (h : Layout floor base xs (.mk a B::ts)) :
    Region floor (finish base xs (.mk a B::ts)) a ∧ RoomFor a B base xs := by
  have r : Region floor (finish base xs (.mk a B::ts)) a := h.regions _ List.mem_cons_self
  refine ⟨r,Below.room (r.below.mono ?_)⟩
  rw [finish_cons]
  exact cursor_le ..

/-- The induction hypothesis at a branch. The descriptor start is
determined by 118 and 119. No separate cursor word is passed in. -/
structure Ready (base : ℕ) (xs : List (Vec n)) (ts : List (Tree n)) (m : Mem) : Prop where
  controller : Controller base ts.length xs m
  descriptors : ∃ p, 256 < p ∧ p + 10*ts.length = base ∧ WordsAt m p (ts.flatMap Tree.header)
  data : ∀ t ∈ ts, LayerJoin.Resident t.source.table m

theorem split_words {l r : List ℤ} (h : WordsAt m p (l++r)) :
    WordsAt m p l ∧ WordsAt m (p+l.length) r := by
  induction l generalizing p with
  | nil => exact ⟨wordsAt_nil _ _,h⟩
  | cons x l ih =>
    rw [List.cons_append,wordsAt_cons] at h
    obtain ⟨left,right⟩ := ih h.2
    exact ⟨wordsAt_cons.mpr ⟨h.1,left⟩,by
      rw [show p+(x::l).length = p+1+l.length by simp; omega]
      exact right⟩

theorem ctrl {xs : List (Vec n)} (c : Controller base j xs m) :
    Controller base j xs (m.update ctl 1) := by
  have hi := c.high
  apply c.keep
  · intro q l u
    simp [Finsupp.update_apply,show ctl = 256 from rfl,show q ≠ 256 by omega]
  · intro q l u
    simp [Finsupp.update_apply,show ctl = 256 from rfl,show q ≠ 256 by omega]

/-- The next source is recovered by preservation from the original
input. Its preparation requires no assumption about the used workspace. -/
theorem Ready.advance {xs : List (Vec n)} {t : Tree n} {ts : List (Tree n)}
    (h : Layout floor base xs (t::ts)) (start : Ready base xs (t::ts) m)
    (post : Controller base ts.length (xs++t.roots) v)
    (keep : ∀ q, 256 < q → (q < base ∨ finish base xs (t::ts) ≤ q ∧ q < floor) → v q = m q) :
    Ready base (xs++t.roots) ts (v.update ctl 1) := by
  have same (q : ℕ) (hi : 256 < q)
      (sep : q < base ∨ finish base xs (t::ts) ≤ q ∧ q < floor) :
      (v.update ctl 1) q = m q := by
    simp only [Finsupp.update_apply,show ctl = 256 from rfl,ite_eq_right hi.ne',keep q hi sep]
  obtain ⟨p,lo,pos,all⟩ := start.descriptors
  rw [List.length_cons] at pos
  rw [List.flatMap_cons] at all
  have tail : WordsAt m (p+10) (ts.flatMap Tree.header) := (split_words all).2
  refine ⟨ctrl post,⟨p+10,by omega,by omega,?_⟩,?_⟩
  · intro i
    have len : (ts.flatMap Tree.header).length = 10 * ts.length := by
      suffices aux : ∀ us : List (Tree n), (us.flatMap Tree.header).length = 10 * us.length from
        aux ts
      intro us
      induction us with
      | nil => rfl
      | cons u us ih =>
        rw [List.flatMap_cons,List.length_append,ih,List.length_cons,
          show u.header.length = 10 from rfl]
        omega
    have lt := i.isLt.trans_eq len
    exact (same _ (by omega) (.inl (by omega))).trans (tail i)
  · intro u hu
    have mem := List.mem_cons_of_mem t hu
    have reg := h.regions u mem
    exact PeelRAM.resident_transfer (start.data u mem) (fun q hq =>
      same q (reg.valid.source hq).1 (.inr ⟨reg.below.source q hq,reg.ends q hq⟩))

#print axioms roots_cons
#print axioms cursor_le
#print axioms Layout.tail
#print axioms split_words
#print axioms ctrl
#print axioms Tree.header
#print axioms roots_length
#print axioms finish_cons
#print axioms Layout.from_quota
#print axioms Layout.head
#print axioms Ready.advance

end Forest
end CVPRelease.AppendRoots
