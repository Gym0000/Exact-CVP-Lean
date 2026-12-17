import ExactCVP.ReleaseSlotsVisit

/-!
# Remaining writes and the exact loop cost

The suffix frame is computed from the unvisited IDs. Each completed store
is outside every subsequent write prefix, even when many keys are equal.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.Slots

variable {w : Window} {u src dst out k j : ℕ} {f : Fin u → ℕ}
variable {m : Memory} {ys zs : List (Fin u)} {i : Fin u}

/-- No iteration scratch is needed when all that remains is the exit test. -/
def pending (out : ℕ) : List (Fin u) → Finset ℕ
  | [] => {ctl}
  | i :: tail => touch out i ∪ pending out tail

theorem pending_sub : pending out zs ⊆ writes out u := by
  induction zs with
  | nil =>
    rw [pending, Finset.singleton_subset_iff]
    exact regs_sub (Finset.mem_union_left _ ctrl_mem)
  | cons i zs ih => exact Finset.union_subset touch_sub ih

theorem pending_avoids (high : 256 < out) (absent : i ∉ zs) :
    out+i.val ∉ pending out zs := by
  induction zs with
  | nil =>
    simp only [pending, Finset.mem_singleton, show ctl = 256 from rfl]
    omega
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at absent
    rw [pending, Finset.mem_union, touch, Finset.mem_insert]
    have ne : out+i.val ≠ out+x.val := fun eq => absent.1 (Fin.ext (Nat.add_left_cancel eq))
    have low : out+i.val ∉ regs := fun h => by have := regs_low h; omega
    exact not_or.mpr ⟨not_or.mpr ⟨ne,low⟩, ih absent.2⟩

theorem pending_after (ord : Ordered f ys) (high : 256 < out) (hk : k < ys.length) :
    out+ys[k].val ∉ pending out (ys.drop (k+1)) := by
  apply pending_avoids high
  have nd : (ys.drop k).Nodup := ord.nodup.drop
  rw [List.drop_eq_getElem_cons hk] at nd
  exact (List.nodup_cons.mp nd).1

structure Finished (src dst out : ℕ) (f : Fin u → ℕ) (ys : List (Fin u))
    (k : ℕ) (v : Memory) : Prop where
  state : StateAt src dst out f ys u 0 v
  ctrl : v ctl = 1
  stored : ∀ i ∈ ys.drop k, v (out+i.val) = (home f i : ℤ)

/-- The proof runs backwards over the remaining countdown. No assumed
contents of the dictionary occur in the induction hypothesis. -/
theorem loop_exact (lay : Layout w src dst out f) (ord : Ordered f ys)
    (balance : k+j = u) (s : StateAt src dst out f ys k j m) :
    Exact w (.whilePos r[21] round) m (17*j+3) (pending out (ys.drop k))
      (Finished src dst out f ys k) := by
  have len := ord.length
  have high := lay.high
  induction j generalizing k m with
  | zero =>
    have eq : k = u := by omega
    subst k
    have off : ¬0 < m (r[21] : Fin 256).val := by
      change ¬0 < m 21
      rw [s.pos.rem]
      simp
    have wide : bits (m (r[21] : Fin 256).val) ≤ (w.env 0).width := by
      change bits (m 21) ≤ _
      rw [s.pos.rem]
      exact Nat.zero_le _
    have nil : ys.drop u = [] := List.drop_eq_nil_of_le len.le
    have ctrl : ctl ∈ pending out (ys.drop u) := by simp [nil, pending]
    exact ⟨_, Steps.whileDone off lay.room wide, ⟨s.ctrl lay ord, by simp, by simp [nil]⟩,
      (SameOutside.refl _ m).update ctrl 1, prefixIn_whileDone off ctrl⟩
  | succ j ih =>
    have hk : k < ys.length := by omega
    have on : 0 < m (r[21] : Fin 256).val := by
      change 0 < m 21
      rw [s.pos.rem]
      omega
    have wide : bits (m (r[21] : Fin 256).val) ≤ (w.env 0).width := by
      change bits (m 21) ≤ _
      rw [s.pos.rem]
      exact address_word ((show j+1 ≤ u by omega).trans lay.count)
    obtain ⟨v,body,⟨next,here⟩,fr,pre⟩ := round_exact lay ord hk (by omega) s
    obtain ⟨z,tail,result,fr',pre'⟩ := ih (by omega : k+1+j = u) (next.ctrl lay ord)
    have keep : z (out+ys[k].val) = (home f ys[k] : ℤ) := by
      rw [fr' _ (pending_after ord high hk)]
      simpa [Finsupp.update_apply, show ctl = 256 from rfl, show out+ys[k].val ≠ 256 by omega]
        using here
    have final : Finished src dst out f ys k z := by
      refine ⟨result.state, result.ctrl, ?_⟩
      intro x hx
      rw [List.drop_eq_getElem_cons hk] at hx
      rcases List.mem_cons.mp hx with rfl | rest
      · exact keep
      · exact result.stored x rest
    rw [List.drop_eq_getElem_cons hk, pending, show 17*(j+1)+3 = 1+14+2+(17*j+3) by omega]
    have ctrl : ctl ∈ touch out ys[k] :=
      Finset.mem_insert_of_mem (Finset.mem_union_left _ ctrl_mem)
    exact ⟨z, Steps.whileMore on lay.room wide body tail, final,
      frame_union_trans (fr.update ctrl 1) fr',
      prefixIn_whileMore on (Finset.mem_union_left _ ctrl) body
        (prefixIn_mono pre Finset.subset_union_left) (prefixIn_mono pre' Finset.subset_union_right)⟩

/-- In the empty case, the only writes are initialization and the exit transfer. -/
def footprint (out u : ℕ) : Finset ℕ := if u = 0 then startup else writes out u

theorem footprint_sub : footprint out u ⊆ writes out u := by
  unfold footprint
  split
  · exact startup_sub.trans regs_sub
  · exact Finset.Subset.refl _

theorem startup_footprint : startup ⊆ footprint out u := by
  unfold footprint
  split
  · exact Finset.Subset.refl _
  · exact startup_sub.trans regs_sub

theorem pending_footprint (ord : Ordered f ys) : pending out ys ⊆ footprint out u := by
  unfold footprint
  split
  · next zero =>
    have nil := List.eq_nil_of_length_eq_zero (ord.length.trans zero)
    simp [nil, pending, startup, Radix.motion]
  · exact pending_sub

/-- The same final memory contains keys, sorted IDs and the dictionary. -/
structure Result (src dst out : ℕ) (f : Fin u → ℕ) (ys : List (Fin u)) (v : Memory) : Prop where
  saved : Groups.Input v src dst out f ys
  pos : Groups.Position u 0 v
  ctrl : v ctl = 1
  ordered : Ordered f ys
  stored : KeysAt v out (home f)

/-- Exact number of executed instructions, including all tests and control transfers. -/
theorem scan_exact (lay : Layout w src dst out f) (ord : Ordered f ys)
    (input : Groups.Input m src dst out f ys) :
    Exact w scan m (17*u+8) (footprint out u) (Result src dst out f ys) := by
  rw [show 17*u+8 = 5+(17*u+3) by omega]
  refine (setup_exact lay.room lay.count input.rows).seq startup_footprint ?_
  rintro v fr ⟨pos,prev,start⟩
  have s : StateAt src dst out f ys 0 u v :=
    ⟨save_input lay ord.length input (fr.mono (startup_sub.trans regs_sub)), pos,
      0, 0, .initial, prev, start⟩
  have path := loop_exact lay ord (Nat.zero_add u) s
  rw [List.drop_zero] at path
  refine path.mono (pending_footprint ord) ?_
  intro z _ result
  exact ⟨result.state.data, result.state.pos, result.ctrl, ord,
    fun i => result.stored i (by simpa using ord.mem i)⟩

/-- Stand-alone scan of any resident ordered permutation, with the library run ABI. -/
theorem scan_run (lay : Layout w src dst out f) (perm : ys.Perm (List.finRange u))
    (sorted : ys.Pairwise (fun i j => f i ≤ f j)) (input : Groups.Input m src dst out f ys) :
    Runs w scan m (17*u+8) (writes out u) (Result src dst out f ys) :=
  (scan_exact lay ⟨perm, sorted⟩ input).runs.mono footprint_sub le_rfl (fun _ _ r => r)

end CVPRelease.Slots
