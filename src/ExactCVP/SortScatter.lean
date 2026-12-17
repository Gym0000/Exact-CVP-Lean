import ExactCVP.SortPlace
import ExactCVP.SortEnds
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

/-- The first j positions are still outstanding. Each cursor marks the
    start of the already filled suffix of its own bucket. -/
def SortPending {u : ℕ} (m : Memory) (dst C : ℕ) (f : Fin u → ℕ) (j : ℕ) : Prop :=
  (∀ c < C, m (dst+C+c) = ((sortStart f c + sortSeen f j c : ℕ) : ℤ)) ∧
  ∀ i : Fin u, j ≤ i.val → m (dst+C+C+sortPos f i) = (i.val : ℤ)

theorem sortPending_init {u dst C : ℕ} {m : Memory} {f : Fin u → ℕ}
    (ends : SortEnds m dst C f) : SortPending m dst C f u := by
  refine ⟨?_, fun i h => False.elim (i.isLt.not_ge h)⟩
  intro c hc
  rw [ends c hc, sortStart_succ, sortSeen_all]

theorem sortPending_keep {u dst C j : ℕ} {m z : Memory} {f : Fin u → ℕ}
    (high : 257 < dst) (fr : SameOutside temps m z) (h : SortPending m dst C f j) :
    SortPending z dst C f j := by
  constructor
  · intro c hc
    exact (sortHeap fr (by omega)).trans (h.1 c hc)
  · intro i hi
    exact (sortHeap fr (by omega)).trans (h.2 i hi)

theorem sortPending_step {w : Window} {u dst C src : ℕ} {m : Memory} {f : Fin u → ℕ}
    (i : Fin u) (hc : f i < C)
    (buckets : m 204 = (C : ℤ)) (sp : m 220 = (src : ℤ)) (dp : m 221 = (dst : ℤ))
    (key : m (src+i.val) = (f i : ℤ))
    (high : 257 < src) (sep : src+u ≤ dst) (top : dst+C+C+u ≤ w.hi)
    (regs : SortRegs m (i.val+1) 0) (pending : SortPending m dst C f (i.val+1)) :
    Runs w (block sortScatterOps) m 11 (temps ∪ rg (dst+C) (C+u))
      (fun z => SortRegs z i.val 0 ∧ SortPending z dst C f i.val) := by
  have pos := sortPos_lt f i
  have cursor : m (dst+C+f i) = ((sortPos f i+1 : ℕ) : ℤ) := by
    rw [pending.1 _ hc, sortSeen_succ f i, ite_eq_left rfl, ← Nat.add_assoc]
    rfl
  have tick := sortScatter_step (w := w) high (by omega) hc (by omega)
    buckets sp dp key cursor regs
  apply tick.mono (sortTwoCells (by omega) (by omega) (by omega) (by omega)) le_rfl
  rintro z fr ⟨regs', moved, put⟩
  refine ⟨regs', ?_, ?_⟩
  · intro c h
    by_cases eq : f i = c
    · subst c
      exact moved
    · have old := pending.1 c h
      rw [sortSeen_succ f i, ite_eq_right eq, Nat.add_zero] at old
      exact (sortUntouched fr (by omega) (by omega) (by omega)).trans old
  · intro k hk
    by_cases eq : k = i
    · subst k
      exact put
    · have ne : sortPos f k ≠ sortPos f i := fun he => eq (sortPos_injective f he)
      have diff : k.val ≠ i.val := fun he => eq (Fin.ext he)
      exact (sortUntouched fr (by omega) (by omega) (by omega)).trans
        (pending.2 k (by omega))

/-- The scatter loop itself requires the endpoints and the keys. It does
    not read the histogram or the old index array. -/
theorem sortScatter_pass {w : Window} {m : Memory} {src dst u C : ℕ} {f : Fin u → ℕ}
    (range : ∀ i, f i < C)
    (size : m 202 = (u : ℤ)) (buckets : m 204 = (C : ℤ))
    (sp : m 220 = (src : ℤ)) (dp : m 221 = (dst : ℤ))
    (keys : KeysAt m src f) (ends : SortEnds m dst C f)
    (high : 257 < src) (sep : src+u ≤ dst) (top : dst+C+C+u ≤ w.hi) :
    Runs w sortScatterCode m (3 + (u*14+3)) (temps ∪ rg (dst+C) (C+u))
      (fun z => SortPending z dst C f 0) := by
  apply sortLoop_run (r := r[202]) (ops := sortScatterOps) (t := 11)
    (by omega) (by decide) (by omega) size Finset.subset_union_left
    (fun _ => 0) rfl (fun j s => SortPending s dst C f j) (sortPending_init ends)
    (fun _ _ _ => sortPending_keep (by omega))
  intro j s hj fr regs h
  let i : Fin u := ⟨j, hj⟩
  exact sortPending_step i (range i)
    ((sortKeepReg fr (by omega) (by decide) (by decide)).trans buckets)
    ((sortKeepReg fr (by omega) (by decide) (by decide)).trans sp)
    ((sortKeepReg fr (by omega) (by decide) (by decide)).trans dp)
    (sortKeepKeys fr high (by omega) keys i) high sep top regs h

theorem sortPending_done {u dst C : ℕ} {m : Memory} {f : Fin u → ℕ}
    (hist : Hist m dst C f) (h : SortPending m dst C f 0) :
    SortedAt m dst C f := by
  refine ⟨hist, ?_⟩
  intro c hc
  refine ⟨sortStart f c, ?_, ?_, ?_⟩
  · rw [← sortStart_succ]
    exact sortStart_le ..
  · simpa only [sortSeen_zero, Nat.add_zero] using h.1 c hc
  · intro i
    obtain ⟨cat, rank⟩ := sortRank_id f c i
    have placed := h.2 ((ids f c).get i) (Nat.zero_le _)
    rw [sortPos, cat, rank, ← Nat.add_assoc] at placed
    exact placed

theorem sortScatter_run {w : Window} {m : Memory} {src dst u C : ℕ} {f : Fin u → ℕ}
    (range : ∀ i, f i < C)
    (size : m 202 = (u : ℤ)) (buckets : m 204 = (C : ℤ))
    (sp : m 220 = (src : ℤ)) (dp : m 221 = (dst : ℤ))
    (keys : KeysAt m src f) (hist : Hist m dst C f) (ends : SortEnds m dst C f)
    (high : 257 < src) (sep : src+u ≤ dst) (top : dst+C+C+u ≤ w.hi) :
    Runs w sortScatterCode m (3 + (u*14+3)) (temps ∪ rg (dst+C) (C+u))
      (fun z => SortedAt z dst C f) :=
  (sortScatter_pass range size buckets sp dp keys ends high sep top).result
    (fun _ fr h => sortPending_done (sortKeepHist fr (by omega) hist) h)

end Pilot.B
