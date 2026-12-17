import ExactCVP.ReleaseWarmClearCacheFrame

/-!
# Two optional full Gram calls in sequence

Linear independence enters here, after the unconditional clearing
result. A single residual array serves both calls. The second call
cannot change the first cache, including while its Gram loop runs.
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

variable {s u : Memory} {m n b f : ℕ} {d : Bases}
  {B : Basis m n} {t : Fin m → ℚ} {w : Fin n → Bool} {x : State} {P : Program}

structure Done (s : Memory) (f : ℕ) (B : Basis m n) (t : Fin m → ℚ) (w : Fin n → Bool)
    (u : Memory) : Prop where
  left : CacheRAM.Materialized (leftCache f m n) (LevelReuse.prepare B (queries B t w).1) u
  right : CacheRAM.Materialized (rightCache f m n) (LevelReuse.prepare B (queries B t w).2) u
  next : u 213 = (finish f m n : ℤ)
  saved : ∀ i, 257 < i → i < limit f m n → u i = s i
  shift : RowAt u f (bitLift w)
  read : observe u f m n = (queries B t w, bitLift w)

theorem observe_keep (lo : 257 < f) (fr : SameOutside (bothWrites f m n) s u) :
    observe u f m n = observe s f m n := by
  have aux (p : ℕ) (hp : 257 < p) (stop : scaleAt p m n < limit f m n) :
      readTarget u p m n = readTarget s p m n := by
    funext i
    have start : 257 < scoreBase p m n := by unfold scoreBase; omega
    have bound : scoreBase p m n + (m*n+m) ≤ scaleAt p m n := Nat.le_add_right ..
    rw [readTarget, readTarget, keep_old fr _ (by omega) (by omega),
      keep_old fr _ (by omega) stop]
  have top := limit_eq f m n
  have tag : Edge.rowView u f n = Edge.rowView s f n :=
    funext fun _ => keep_old fr _ (by omega) (by omega)
  have ll : 257 < leftBase f n := lo.trans_le (Nat.le_add_right ..)
  have lr : 257 < rightBase f m n := by rw [rightBase, after_eq]; omega
  exact Prod.ext (Prod.ext (aux _ ll (left_end ..)) (aux _ lr (right_end ..))) tag

theorem both_exact (low : 257 < f) (out : Result d f b B t w s)
    (fields : ∀ i j, WarmTargets.Fits b (B i j)) (rank : LinearIndependent ℚ B.col) :
    ∃ u, ExactRun (cacheWindow f m n b) both s u (bothTicks m n) (bothWrites f m n) ∧
      Done s f B t w u := by
  let H := cacheWindow f m n b
  have lp := high_limit low m n
  have la : 257 < leftCache f m n := lp.trans_le (Nat.le_add_right ..)
  have lb : 257 < rightCache f m n := la.trans_le (Nat.le_add_right ..)
  have split : leftCache f m n ≤ rightCache f m n := Nat.le_add_right ..
  have top : rightCache f m n ≤ H.hi := Nat.le_add_right ..
  obtain ⟨wl, wr⟩ := widths out.warm fields
  obtain ⟨a, length, h⟩ := lengths_exact low b out.height out.warm.regs.len out.next
  obtain ⟨v, pointers, head, addr, cur⟩ := locate_exact low b h
  have start := (length.seq pointers).enlarge (held_sub (f := f) (m := m) (n := n))
  obtain ⟨den, gram⟩ := keep_source start.frame (left_low low m n) (left_end f m n) out.left
  obtain ⟨y, first, cache⟩ := call_exact (r := r[239]) head (by decide) (left_low low m n)
    (left_end f m n) le_rfl top addr cur den gram wl rank
  have keep := call_keep first.frame lp la
  have hy : Saved f m n y := head.keep (fun i hi => keep i (by omega))
  have old := (keep 240 (by decide)).trans cur
  obtain ⟨z, advance, next, cells⟩ := next_exact (W := H) la top old hy.cols hy.one
  have hz : Saved f m n z := hy.keep (fun i hi =>
    advance.frame i (by rw [Finset.mem_insert, Finset.mem_singleton]; omega))
  have path₁ := first.enlarge first_sub
  have movePtr := advance.enlarge (next_sub (f := f) (m := m) (n := n))
  have fr := (start.frame.trans path₁.frame).trans movePtr.frame
  obtain ⟨den', gram'⟩ := keep_source fr (right_low low m n) (right_end f m n) out.right
  obtain ⟨v', second, cache'⟩ := call_exact (r := r[238]) hz (by decide) (right_low low m n)
    (right_end f m n) split le_rfl hz.right next den' gram' wr rank
  have keep' := call_keep second.frame lp lb
  obtain ⟨u, last, exitPtr⟩ := exit_exact (W := H) lb (n := n) le_rfl
    ((keep' 240 (by decide)).trans next) ((keep' 241 (by decide)).trans cells)
  have saved := keep_first low cache
    (advance.frame.union_trans (second.frame.union_trans last.frame))
  have saved' := keep_cache cache' (u := u) (fun i hi _ =>
    last.frame i (by rw [Finset.mem_singleton]; omega))
  have path := start.seq (path₁.seq (movePtr.seq ((second.enlarge second_sub).seq
    (last.enlarge exit_sub))))
  have endp := limit_eq f m n
  exact ⟨u, path, saved, saved', exitPtr, keep_old path.frame,
    fun i => (keep_old path.frame _ (by omega) (by omega)).trans (out.shift i),
    (observe_keep low path.frame).trans out.read⟩

theorem both_runs (low : 257 < f) (out : Result d f b B t w s)
    (fields : ∀ i j, WarmTargets.Fits b (B i j)) (rank : LinearIndependent ℚ B.col) :
    Runs (cacheWindow f m n b) both s (bothTicks m n) (bothWrites f m n) (Done s f B t w) := by
  obtain ⟨_, path, result⟩ := both_exact low out fields rank
  exact path.runs result

theorem both_placed (low : 257 < f) (out : Result d f b B t w x.mem)
    (fields : ∀ i j, WarmTargets.Fits b (B i j)) (rank : LinearIndependent ℚ B.col)
    (live : x.halted = false) (here : At P x.pc (TapeRAM.image both x.pc)) :
    ∃ y, CacheRAM.Charged (cacheWindow f m n b) P x y both 355 (bothTicks m n)
        (bothWrites f m n) (Done x.mem f B t w) ∧
      DenomRAM.Billed P x y (bothTicks m n) ∧
      ∀ k ≤ bothTicks m n, ∀ v ∈ (run P k x).support,
        ∀ i, 257 < i → i < limit f m n → v.mem i = x.mem i := by
  obtain ⟨_, path, post⟩ := both_exact low out fields rank
  obtain ⟨y, ret⟩ := CacheRAM.charge path post both_size live here
  exact ⟨y, ret, QueryRAM.billed path both_clean live here ret.deterministic ret.live,
    fun k hk v hv => keep_old (ret.frame_at hk hv)⟩

#print axioms both_exact
#print axioms both_runs
#print axioms both_placed

end Caches
end CVPRelease.WarmClear
