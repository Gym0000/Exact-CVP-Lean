import ExactCVP.ReleaseChunksSteps

/-! Countdown composition and the streaming prefix invariant. -/

namespace CVPRelease.Chunks

open CVP.BlockSearch
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {w : Window} {m u : Memory} {src dst N T : ℕ}

/-- Exact-length counterpart of the library countdown rule. Control transfers
update cell 256 even on the last failed test. -/
theorem Exact.countdown {r : Fin 256} {body : Text} {n ticks : ℕ} {E : Finset ℕ}
    {I : ℕ → Memory → Prop}
    (room : ctl < w.hi) (ctrl : ctl ∈ E) (hi : n ≤ w.hi)
    (counter : ∀ j s, I j s → s r.val = (j : ℤ))
    (stable : ∀ j s, I j s → I j (s.update ctl 1))
    (round : ∀ j s, j < n → I (j+1) s → ∃ v, Exact w body s v ticks E ∧ I j v)
    (initial : I n m) :
    ∃ v, Exact w (.whilePos r body) m v (n * (ticks + 3) + 3) E ∧ I 0 v ∧ v ctl = 1 := by
  have test := counter n m initial
  have width : bits (m r.val) ≤ (w.env 0).width := test ▸ address_word hi
  induction n generalizing m with
  | zero =>
    have off : ¬0 < m r.val := by omega
    rw [Nat.zero_mul, Nat.zero_add]
    exact ⟨_, ⟨Steps.whileDone off room width, (SameOutside.refl E m).update ctrl 1,
      prefixIn_whileDone off ctrl⟩, stable _ _ initial, by simp⟩
  | succ j ih =>
    have on : 0 < m r.val := by omega
    obtain ⟨v, step, next⟩ := round j m (Nat.lt_succ_self _) initial
    have back := stable _ _ next
    have backTest := counter _ _ back
    have smaller : j ≤ w.hi := by omega
    obtain ⟨z, rest, done, control⟩ := ih (m := v.update ctl 1) smaller
      (fun i s h => round i s (by omega)) back backTest (backTest ▸ address_word smaller)
    rw [show (j+1) * (ticks+3)+3 = 1+ticks+2+(j*(ticks+3)+3) by rw [Nat.succ_mul]; omega]
    exact ⟨z, ⟨Steps.whileMore on room width step.steps rest.steps,
      (step.frame.update ctrl 1).trans rest.frame,
      prefixIn_whileMore on ctrl step.steps step.writes rest.writes⟩, done, control⟩

/-- One word per index, with no injectivity, ordering or sign restriction. -/
def TableAt (m : Memory) (p : ℕ) {n : ℕ} (f : Fin n → ℤ) : Prop :=
  ∀ i, m (p + i.val) = f i

theorem TableAt.words {p n : ℕ} {f : Fin n → ℤ} (h : TableAt m p f) :
    WordsAt m p (List.ofFn f) := by
  intro i
  simpa [List.get_eq_getElem] using h ⟨i.val, by simpa using i.isLt⟩

theorem tableAt_of_words {p n : ℕ} {f : Fin n → ℤ} (h : WordsAt m p (List.ofFn f)) :
    TableAt m p f := by
  intro i
  simpa using wordsAt_get h i.val (by simp)

theorem Args.keep {b : ℕ} (a : Args m src dst N T b) (lay : Layout w src dst N T)
    (fr : SameOutside (copyWrites dst T) m u) : Args u src dst N T b :=
  ⟨(fr _ (lay.args_outside (by decide) (by decide))).trans a.source,
   (fr _ (lay.args_outside (by decide) (by decide))).trans a.target,
   (fr _ (lay.args_outside (by decide) (by decide))).trans a.length,
   (fr _ (lay.args_outside (by decide) (by decide))).trans a.size,
   (fr _ (lay.args_outside (by decide) (by decide))).trans a.index⟩

theorem TableAt.keep {f : Fin N → ℤ} (h : TableAt m src f) (lay : Layout w src dst N T)
    (fr : SameOutside (copyWrites dst T) m u) : TableAt u src f :=
  fun i => (fr _ (lay.source_outside i.isLt)).trans (h i)

theorem regs_subset (dst T : ℕ) : rg 20 6 ⊆ copyWrites dst T :=
  fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h)

theorem control_mem (dst T : ℕ) : ctl ∈ copyWrites dst T :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self 256))

theorem Layout.slot_free (lay : Layout w src dst N T) (i : Fin T) :
    dst + i.val ∉ rg 20 6 ∧ dst + i.val ≠ ctl := by
  have free := lay.dstFree i.val i.isLt
  rw [mem_reserved] at free
  rw [mem_rg]
  change _ ∧ dst + i.val ≠ 256
  omega

/-- `left` counts words still to be copied. No fact about a later slot is
needed until the round that overwrites it. -/
structure Streaming (src dst : ℕ) (hN : 0 < N) (b : Fin (blocks N T)) (f : Fin N → ℤ)
    (left : ℕ) (s : Memory) : Prop where
  args : Args s src dst N T b.val
  source : TableAt s src f
  live : Live s left (cursor b (T - left)) (dst + (T - left))
  copied : ∀ i : Fin T, i.val < T - left → s (dst + i.val) = chunk hN f b i

variable {hN : 0 < N} {b : Fin (blocks N T)} {f : Fin N → ℤ}

theorem Streaming.control {left : ℕ} (s : Streaming src dst hN b f left m)
    (lay : Layout w src dst N T) : Streaming src dst hN b f left (m.update ctl 1) := by
  have fr := (SameOutside.refl (copyWrites dst T) m).update (control_mem dst T) 1
  refine ⟨s.args.keep lay fr, s.source.keep lay fr, ?_, ?_⟩
  · have eq : ctl = 256 := rfl
    constructor <;> simp [eq, Finsupp.update_apply, s.live.one, s.live.remaining,
      s.live.offset, s.live.pointer]
  · intro i hi
    simp [Finsupp.update_apply, (lay.slot_free i).2, s.copied i hi]

/-- Only the selected addresses have to carry words within the width budget. -/
def FitsChunk (w : Window) (hN : 0 < N) (b : Fin (blocks N T)) (f : Fin N → ℤ) : Prop :=
  ∀ i, bits (chunk hN f b i) ≤ (w.env 0).width

theorem Streaming.round {j : ℕ} (s : Streaming src dst hN b f (j + 1) m)
    (lay : Layout w src dst N T) (wide : FitsChunk w hN b f) (hj : j < T) :
    ∃ v, Exact w copyBody m v 8 (copyWrites dst T) ∧ Streaming src dst hN b f j v := by
  let i : Fin T := ⟨T - (j + 1), by omega⟩
  have old : T - (j + 1) = i.val := rfl
  have next : T - j = i.val + 1 := by omega
  have si := cursor_lt hN b i.val
  have sn := lay.srcEnd
  have dt := lay.dstEnd
  have read : m (src + cursor b i.val) = chunk hN f b i := s.source (address hN b i)
  have live : Live m (j + 1) (cursor b i.val) (dst + i.val) := s.live
  obtain ⟨u, fetch, live', put, _, _⟩ := fetch_exact lay.room (by omega) (by omega)
    (lay.srcFree _ si) (lay.dstFree _ i.isLt) s.args.source live read (wide i)
  have sub : insert (dst + i.val) (rg 20 6) ⊆ copyWrites dst T := by
    apply Finset.insert_subset
    · exact Finset.mem_union_right _ (mem_rg.mpr ⟨Nat.le_add_right .., by omega⟩)
    · exact regs_subset dst T
  have fst := fetch.mono sub
  obtain ⟨v, advance, live''⟩ := advance_exact hN b lay.room (by omega) (by omega)
    (by omega) (s.args.keep lay fst.frame).length live'
  have path := fst.seq (advance.mono (regs_subset dst T))
  refine ⟨v, path, s.args.keep lay path.frame, s.source.keep lay path.frame, ?_, ?_⟩
  · rw [next, ← Nat.add_assoc]
    exact live''
  · intro k hk
    rw [advance.frame _ (lay.slot_free k).1]
    by_cases eq : k = i
    · subst k
      exact put
    · have ne : k.val ≠ i.val := fun h => eq (Fin.ext h)
      have diff : dst + k.val ≠ dst + i.val := by omega
      rw [fetch.frame _ (by simp only [Finset.mem_insert, diff, (lay.slot_free k).1, or_self,
        not_false_eq_true])]
      exact s.copied k (by omega)

end CVPRelease.Chunks
