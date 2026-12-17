import ExactCVP.ReleaseLabelMaterialRow

namespace CVPRelease.LabelMaterial

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

/-- Both passes visit occurrences in increasing order. The countdown is
in 232, the forward index in 233, and 231 holds one. -/
def beginOps : Ops :=
  [.const ⟨231, by decide⟩ 1, .mul ⟨232, by decide⟩ ⟨221, by decide⟩ ⟨231, by decide⟩]

def indexOps : Ops :=
  [.sub ⟨233, by decide⟩ ⟨221, by decide⟩ ⟨232, by decide⟩,
   .sub ⟨232, by decide⟩ ⟨232, by decide⟩ ⟨231, by decide⟩]

def scan (body : Text) : Text :=
  .seq (block beginOps) (.whilePos ⟨232, by decide⟩ (.seq (block indexOps) body))

def scanTicks (r cost : ℕ) := 2 + (r*(2+cost+3)+3)

def outer : Finset ℕ := {231,232,233,256}
def scanWrites (F out : Finset ℕ) := (outer ∪ F) ∪ out

variable {W : Window} {s t : Memory} {r k cost : ℕ} {body : Text}
  {F out : Finset ℕ}

theorem begin_exact (room : 256 < W.hi) (lim : r ≤ W.hi) (count : s 221 = (r : ℤ)) :
    ∃ z, ExactRun W (block beginOps) s z 2 outer ∧ z 231 = 1 ∧ z 232 = (r : ℤ) := by
  have wr : addressBits r ≤ (W.env 0).width := address_word lim
  have w1 : bits 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W beginOps s := by
    simp [beginOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      operands, memoryAddresses, Finsupp.update_apply, count, wr, w1]
    omega
  have writes : writesIn outer beginOps s := by
    simp [beginOps, writesIn, Named.Op.lower, writeAddress, outer]
  refine ⟨_, ExactRun.ofBlock _ safe writes, ?_, ?_⟩ <;>
    simp [beginOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, count]

theorem index_exact (j : Fin r) (room : 256 < W.hi) (lim : r ≤ W.hi)
    (count : s 221 = (r : ℤ)) (one : s 231 = 1) (left : s 232 = ((j.val+1 : ℕ) : ℤ)) :
    ∃ z, ExactRun W (block indexOps) s z 2 outer ∧ z 231 = 1 ∧ z 232 = (j.val : ℤ) ∧
      z 233 = (j.rev.val : ℤ) := by
  have wr : addressBits r ≤ (W.env 0).width := address_word lim
  have w1 : bits 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wk : bits ((j.val : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (j.isLt.trans_le lim)
  have safe : safeBlock W indexOps s := by
    simp [indexOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      operands, memoryAddresses, Finsupp.update_apply, count, one, left, wr, w1, wk]
    omega
  have writes : writesIn outer indexOps s := by
    simp [indexOps, writesIn, Named.Op.lower, writeAddress, outer]
  refine ⟨_, ExactRun.ofBlock _ safe writes, ?_, ?_, ?_⟩ <;>
    simp [indexOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, count, one, left,
      Fin.rev]

def On (R : Finset ℕ) (s t : Memory) : Prop := ∀ a ∈ R, t a = s a

theorem on_frame {R : Finset ℕ} (sep : Disjoint R F) (fr : SameOutside F s t) :
    On R s t := fun a ha => fr a (Finset.disjoint_left.mp sep ha)

/-- Partial outputs for a scan. The entry memory is retained for transporting
any read-only input predicates through the exact write frame. -/
structure Visited (s : Memory) (F out : Finset ℕ) (post : Fin r → Memory → Prop)
    (k : ℕ) (t : Memory) : Prop where
  fr : SameOutside (scanWrites F out) s t
  one : t 231 = 1
  left : t 232 = (k : ℤ)
  done : ∀ j : Fin r, j.val < r-k → post j t

theorem scan_exact (room : 256 < W.hi) (lim : r ≤ W.hi) (count : s 221 = (r : ℤ))
    (slice : Fin r → Finset ℕ) (post : Fin r → Memory → Prop)
    (high : ∀ a ∈ out, 256 < a)
    (low : ∀ a ∈ F, a ≤ 256)
    (free : 221 ∉ F ∧ 231 ∉ F ∧ 232 ∉ F)
    (sub : ∀ i, slice i ⊆ out)
    (sep : ∀ i j, i ≠ j → Disjoint (slice i) (slice j))
    (keep : ∀ i a b, post i a → On (slice i) a b → post i b)
    (step : ∀ (i : Fin r) a, SameOutside (scanWrites F out) s a → a 231 = 1 →
      a 233 = (i.val : ℤ) → ∃ z, ExactRun W body a z cost (F ∪ slice i) ∧ post i z) :
    ∃ z, ExactRun W (scan body) s z (scanTicks r cost) (scanWrites F out) ∧ ∀ i, post i z := by
  have away (i : Fin r) : Disjoint (slice i) (outer ∪ F) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have := high a (sub i ha)
    rcases Finset.mem_union.mp hb with ho | hf
    · simp only [outer, Finset.mem_insert, Finset.mem_singleton] at ho
      omega
    · exact Nat.not_lt_of_ge (low a hf) this
  have small (a : ℕ) (ha : a ≤ 256) : a ∉ out := fun e => Nat.not_lt_of_ge ha (high _ e)
  have outerSub : outer ⊆ scanWrites F out :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have ctrl : ctl ∈ outer := by decide
  have stable (k : ℕ) (a : Memory) (v : Visited s F out post k a) :
      Visited s F out post k (a.update ctl 1) := by
    have fr := (SameOutside.refl ({256} : Finset ℕ) a).update (a := ctl) (by decide) 1
    refine ⟨v.fr.update (outerSub ctrl) _, (fr _ (by decide)).trans v.one,
      (fr _ (by decide)).trans v.left, fun i hi => keep i _ _ (v.done i hi) ?_⟩
    exact on_frame ((away i).mono_right (Finset.singleton_subset_iff.mpr
      (Finset.mem_union_left _ ctrl))) fr
  have bodyStep (k : ℕ) (a : Memory) (hk : k < r) (v : Visited s F out post (k+1) a) :
      ∃ z, ExactRun W (.seq (block indexOps) body) a z (2+cost) (scanWrites F out) ∧
        Visited s F out post k z := by
    let i := (⟨k,hk⟩ : Fin r).rev
    have ix : i.val = r-(k+1) := by simp [i, Fin.rev]
    have fixed := (v.fr 221 (by simp [scanWrites, outer, free.1, small 221 (by decide)])).trans count
    obtain ⟨b, next, one, left, idx⟩ := index_exact ⟨k,hk⟩ room lim fixed v.one v.left
    have next' := next.enlarge outerSub
    obtain ⟨z, path, wrote⟩ := step i b (v.fr.trans next'.frame) one idx
    have eq (j : ℕ) (hj : j ≤ 256) (freej : j ∉ F) : z j = b j :=
      path.frame j (fun e => (Finset.mem_union.mp e).elim freej
        (fun hs => small j hj (sub i hs)))
    have full := next'.seq (path.enlarge (Finset.union_subset_union Finset.subset_union_right (sub i)))
    refine ⟨z, full, v.fr.trans full.frame, (eq 231 (by decide) free.2.1).trans one,
      (eq 232 (by decide) free.2.2).trans left, ?_⟩
    intro j hj
    by_cases same : j = i
    · exact same.symm ▸ wrote
    have ne : j.val ≠ i.val := fun e => same (Fin.ext e)
    have pre := keep j _ _ (v.done j (by omega))
      (on_frame ((away j).mono_right Finset.subset_union_left) next.frame)
    exact keep j _ _ pre (on_frame (Finset.disjoint_union_right.mpr
      ⟨(away j).mono_right Finset.subset_union_right, sep j i same⟩) path.frame)
  obtain ⟨a, start, one, cnt⟩ := begin_exact room lim count
  have first := start.enlarge outerSub
  obtain ⟨z, loop, done, _⟩ := ExactRun.countdown (r := 232) (I := Visited s F out post)
    room (outerSub ctrl) lim (fun _ _ v => v.left) stable bodyStep
    (show Visited s F out post r a from ⟨first.frame, one, cnt, fun _ h => by omega⟩)
  exact ⟨z, first.seq loop, fun i => done.done i i.isLt⟩

#print axioms scan
#print axioms scan_exact

end CVPRelease.LabelMaterial
