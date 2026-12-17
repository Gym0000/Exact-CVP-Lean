import ExactCVP.ReleaseAppendRootsLoop

/-!
# A counted chronological table in caller memory

The logical count is part of the representation. Flat memory alone
cannot distinguish two lists of different lengths at stride zero.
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

variable {n base left src t : ℕ} {m v : Mem} {xs ys : List (Vec n)}

def cursor (base : ℕ) (xs : List (Vec n)) := base + xs.length*n

theorem cursor_append (base : ℕ) (xs ys : List (Vec n)) :
    cursor base (xs++ys) = cursor base xs + ys.length*n := by
  rw [cursor,cursor,List.length_append,Nat.add_mul,Nat.add_assoc]

theorem cw_size (xs : List (Vec n)) : (cw xs).length = xs.length*n := by
  induction xs with
  | nil => simp [cw]
  | cons x xs ih =>
    change (vw x ++ cw xs).length = _
    rw [List.length_append,ih,List.length_cons,Nat.succ_mul,vw,List.length_ofFn,Nat.add_comm]

theorem join_words {l r : List ℤ} (h : WordsAt m base l) (g : WordsAt m (base+l.length) r) :
    WordsAt m base (l++r) := by
  induction l generalizing base with
  | nil => exact g
  | cons x l ih =>
    rw [wordsAt_cons] at h
    rw [List.cons_append,wordsAt_cons]
    exact ⟨h.1,ih h.2 (by rw [show base+1+l.length = base+(x::l).length by simp; omega]; exact g)⟩

theorem join_rows (h : WordsAt m base (cw xs)) (g : WordsAt m (cursor base xs) (cw ys)) :
    WordsAt m base (cw (xs++ys)) := by
  rw [show cw (xs++ys) = cw xs ++ cw ys from List.flatMap_append]
  exact join_words h (by rw [cw_size]; exact g)

/-- No assumption on the unwritten part of the reservation. -/
structure Controller (base left : ℕ) (xs : List (Vec n)) (m : Mem) : Prop where
  high : 256 < base
  stored : m 117 = (xs.length : ℤ)
  ptr : m 118 = (base : ℤ)
  remaining : m 119 = (left : ℤ)
  words : WordsAt m base (cw xs)

theorem Controller.empty (hi : 256 < base) (z : m 117 = 0) (p : m 118 = (base : ℤ))
    (r : m 119 = (left : ℤ)) : Controller base left ([] : List (Vec n)) m :=
  ⟨hi,z,p,r,wordsAt_nil m base⟩

theorem Controller.table (c : Controller base left xs m) : Edge.TableAt m base xs.get :=
  (PeelRAM.words_iff ..).mp c.words

/-- Only the two published table registers are used to recover the list. -/
def readback (n : ℕ) (m : ℕ → ℤ) : List (Vec n) :=
  List.ofFn fun i : Fin (m 117).toNat => fun j : Fin n =>
    m ((m 118).toNat + i.val*n + j.val)

theorem Controller.read (c : Controller base left xs m) : readback n m = xs := by
  change List.ofFn (Edge.tableView m (m 118).toNat (m 117).toNat n) = xs
  rw [c.ptr,c.stored,Int.toNat_natCast,Int.toNat_natCast]
  have eq : Edge.tableView m base xs.length n = xs.get :=
    funext fun i => funext fun j => c.table i j
  rw [eq,List.ofFn_get]

theorem Controller.branch (c : Controller base left xs m) :
    (0 < m 119 ↔ 0 < left) ∧ (m 119 = 0 ↔ left = 0) := by
  rw [c.remaining]
  omega

theorem Controller.keep (c : Controller base left xs m)
    (regs : ∀ q, 117 ≤ q → q ≤ 119 → v q = m q)
    (before : ∀ q, base ≤ q → q < cursor base xs → v q = m q) :
    Controller base left xs v := by
  refine ⟨c.high,(regs 117 le_rfl (by decide)).trans c.stored,
    (regs 118 (by decide) (by decide)).trans c.ptr,
    (regs 119 (by decide) le_rfl).trans c.remaining,?_⟩
  intro i
  have lt := i.isLt.trans_le (cw_size _).le
  exact (before _ (Nat.le_add_right ..) (Nat.add_lt_add_left lt base)).trans (c.words i)

/-- The collector preserves the entire low bank except its five temporaries,
the compiler cell, and the two controller counters. -/
theorem bank {dst q : ℕ} (hi : 256 < dst) (fr : SameOutside (writes dst t) m v)
    (low : q < 256) (temp : q < 20 ∨ 25 ≤ q) (len : q ≠ 117) (rem : q ≠ 119) :
    v q = m q := fr _ (by rw [mem_writes]; omega)

theorem outside {dst q : ℕ} (fr : SameOutside (writes dst t) m v)
    (hi : 256 < q) (apart : q < dst ∨ dst+t ≤ q) : v q = m q :=
  fr _ (by rw [mem_writes]; omega)

theorem earlier (c : Controller base left xs m) (fr : SameOutside (writes (cursor base xs) t) m v) :
    WordsAt v base (cw xs) := by
  intro i
  have hi := c.high
  have lt := i.isLt.trans_le (cw_size _).le
  exact (outside fr (by omega) (.inl (Nat.add_lt_add_left lt base))).trans (c.words i)

/-- Both halves are retained as separate facts, including the physical
one-past-end pointer for the next invocation. -/
structure Appended (src base left : ℕ) (xs ys : List (Vec n)) (m v : Mem) : Prop where
  controller : Controller base left (xs++ys) v
  prior : WordsAt v base (cw xs)
  fresh : WordsAt v (cursor base xs) (cw ys)
  copied : Copied src (cursor base xs) (ys.length*n) xs.length ys.length left m v
  frame : SameOutside (writes (cursor base xs) (ys.length*n)) m v

theorem append (c : Controller base (left+1) xs m) (words : WordsAt m src (cw ys))
    (copy : Copied src (cursor base xs) (ys.length*n) xs.length ys.length left m v)
    (fr : SameOutside (writes (cursor base xs) (ys.length*n)) m v) :
    Appended src base left xs ys m v := by
  have prev := earlier c fr
  have fresh : WordsAt v (cursor base xs) (cw ys) := by
    intro i
    have lt := i.isLt.trans_le (cw_size _).le
    exact (copy.words i.val lt).trans (words i)
  have hi : 256 < cursor base xs := c.high.trans_le (Nat.le_add_right ..)
  refine ⟨⟨c.high,?_,(bank hi fr (by decide) (by decide) (by decide) (by decide)).trans c.ptr,
    copy.pending,join_rows prev fresh⟩,prev,fresh,copy,fr⟩
  rw [List.length_append]
  exact copy.stored

theorem Appended.endPtr (r : Appended src base left xs ys m v) :
    v 23 = (cursor base (xs++ys) : ℤ) := by
  rw [cursor_append]
  exact r.copied.live.dst

theorem Appended.read (r : Appended src base left xs ys m v) (i : Fin ys.length) (j : Fin n) :
    v (base + (xs.length+i.val)*n + j.val) = ys.get i j := by
  rw [Nat.add_mul,← Nat.add_assoc]
  exact (PeelRAM.words_iff ..).mp r.fresh i j

theorem Appended.debit (r : Appended src base left xs ys m v)
    (c : Controller base (left+1) xs m) (actual : m 212 = (ys.length : ℤ)) :
    v 117 = m 117 + m 212 ∧ v 119 = m 119 - 1 := by
  rw [r.copied.stored,r.copied.pending,c.stored,c.remaining,actual]
  omega

#print axioms cursor_append
#print axioms cw_size
#print axioms join_words
#print axioms join_rows
#print axioms Controller.empty
#print axioms Controller.table
#print axioms Controller.branch
#print axioms bank
#print axioms outside
#print axioms Appended.endPtr
#print axioms cursor
#print axioms readback
#print axioms Controller.read
#print axioms Controller.keep
#print axioms earlier
#print axioms append
#print axioms Appended.read
#print axioms Appended.debit

end CVPRelease.AppendRoots
