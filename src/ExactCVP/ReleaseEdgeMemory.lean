import ExactCVP.ReleaseEdgeTile

/-!
# Memory-only and library array interfaces

Read-only views below occur solely in the specification. The imported
`Text` values are closed and take no Lean arguments. Two payload bits per
input magnitude bit in `W.width` suffice, since the address part of the
machine envelope pays for the dimension.
-/

namespace CVPRelease.Edge

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)

variable {W : Window} {m : Memory} {p q out T d w : ℕ} {X Y : IntTable T d}

theorem accWidth_fits (dim : d ≤ W.hi) (width : 2*w ≤ W.width) :
    accWidth w d ≤ (W.env 0).width := by
  have hd : d.size ≤ addressBits W.hi := Nat.size_le_size dim
  simp only [accWidth, Window.env, Nat.max_zero]
  omega

theorem TileLayout.dim_bound (lay : TileLayout W p q out T d) (ht : 0 < T) : d ≤ W.hi :=
  (Nat.le_mul_of_pos_left d ht).trans ((Nat.le_add_left ..).trans lay.pEnd)

/-- Exactly the row-major integer encoding from the library. -/
theorem tableAt_iff_words : TableAt m p X ↔ WordsAt m p (zm (Matrix.of X)) := by
  rw [tableAt_iff_flat, rowAt_iff_words]
  have eq : List.ofFn (fun k : Fin (T*d) => X k.divNat k.modNat) = zm (Matrix.of X) := by
    rw [List.ofFn_mul]
    unfold zm
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    apply congrArg List.ofFn
    funext r
    let k : Fin (T*d) := ⟨i.val*d + r.val, flat_bound i r⟩
    have ke : k = finProdFinEquiv (i,r) := by
      apply Fin.ext
      change i.val*d + r.val = r.val + d*i.val
      rw [Nat.mul_comm, Nat.add_comm]
    have ij : (k.divNat, k.modNat) = (i,r) := by
      rw [ke]
      exact finProdFinEquiv.symm_apply_apply (i,r)
    exact congrArg₂ X (congrArg Prod.fst ij) (congrArg Prod.snd ij)
  rw [eq]

/-- A flat payload hypothesis, with no bound on any other memory cell. -/
def RegionFits (m : Memory) (p n w : ℕ) : Prop :=
  ∀ k < n, bits (m (p + k)) ≤ w

def rowView (m : Memory) (p d : ℕ) : Fin d → ℤ := fun r => m (p + r.val)

def tableView (m : Memory) (p T d : ℕ) : IntTable T d :=
  fun i => rowView m (p + i.val*d) d

theorem RegionFits.rows (h : RegionFits m p (T*d) w) : FitsTable w (tableView m p T d) := by
  intro i r
  unfold tableView rowView
  rw [Nat.add_assoc]
  exact h _ (flat_bound i r)

/-- This contract uses only entry memory, the selected addresses and the
word budget. It returns the signed integer in register 22. -/
theorem edge_from_memory (lay : RowLayout W p q d) (left : m 27 = (p : ℤ))
    (right : m 28 = (q : ℤ)) (dim : m 202 = (d : ℤ))
    (hx : RegionFits m p d w) (hy : RegionFits m q d w) (width : 2*w ≤ W.width) :
    Runs W edgeText m (edgeTicks d) edgeWrites
      (Scored p q w (rowView m p d) (rowView m q d)) :=
  edge_run lay ⟨left, right, dim, fun _ => rfl, fun _ => rfl⟩
    (fun i => hx _ i.isLt) (fun i => hy _ i.isLt)
    (accWidth_fits ((Nat.le_add_left ..).trans lay.pEnd) width)

/-- Matrix entry directly from memory, without supplying logical tables. -/
theorem tile_from_memory (lay : TileLayout W p q out T d) (args : TileArgs p q out T d m)
    (hx : RegionFits m p (T*d) w) (hy : RegionFits m q (T*d) w) (width : 2*w ≤ W.width) :
    Runs W tileText m (tileTicks T d) (tileWrites out T)
      (Written p q out w (tableView m p T d) (tableView m q T d)) := by
  obtain ⟨_, path, result⟩ := tile_exact_when_active lay
    ⟨args, fun _ _ => rfl, fun _ _ => rfl⟩ hx.rows hy.rows
    (fun ht => accWidth_fits (lay.dim_bound ht) width)
  exact path.runs result

/-- Machine-level statement using only the initial machine state and caller
placement. Each final cell is specified by its two physical source rows. -/
theorem tile_from_memory_placed (P : Program) (s : State) (L : ℕ)
    (lay : TileLayout W p q out T d) (args : TileArgs p q out T d s.mem)
    (hx : RegionFits s.mem p (T*d) w) (hy : RegionFits s.mem q (T*d) w)
    (width : 2*w ≤ W.width) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered tileText) s.pc)) (limit : s.pc + 34 ≤ L) :
    ∃ z : State, run P (tileTicks T d) s = PMF.pure z ∧
      z.pc = s.pc + 34 ∧ z.halted = false ∧ TileArgs p q out T d z.mem ∧
      (∀ i j : Fin T, z.mem (out + i.val*T + j.val) =
        Split.intEdge (rowView s.mem (p + i.val*d) d) (rowView s.mem (q + j.val*d) d) ∧
        bits (z.mem (out + i.val*T + j.val)) ≤ accWidth w d) ∧
      LinkedBounds.PrefixBounds P s (tileTicks T d) W.hi (W.env L).width ∧
      z.time ≤ s.time + W.unit L * (19 * ((T^2+1)*(d+1))) ∧
      WritePrefix P s (tileTicks T d) (tileWrites out T) ∧
      ∀ k ≤ tileTicks T d, ∀ v ∈ (run P k s).support, SameOutside (tileWrites out T) s.mem v.mem := by
  obtain ⟨_, path, result⟩ := tile_exact_when_active lay
    ⟨args, fun _ _ => rfl, fun _ _ => rfl⟩ hx.rows hy.rows
    (fun ht => accWidth_fits (lay.dim_bound ht) width)
  obtain ⟨z, pc, running, post, span, cost, writes, frame⟩ := path.placed
    (post := Written p q out w (tableView s.mem p T d) (tableView s.mem q T d))
    result P s rfl live code L limit
  exact ⟨z, span.run, pc, running, post.input.args, fun i j => ⟨post.matrix i j, post.bound i j⟩,
    span.prefix, cost.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (tile_rate T d).2) _),
    writes, frame⟩

/-- Public list interface, preserving both input arrays and the descriptor. -/
theorem tile_words_run (lay : TileLayout W p q out T d) (args : TileArgs p q out T d m)
    (xs : WordsAt m p (zm (Matrix.of X))) (ys : WordsAt m q (zm (Matrix.of Y)))
    (hx : FitsTable w X) (hy : FitsTable w Y) (width : 2*w ≤ W.width) :
    Runs W tileText m (tileTicks T d) (tileWrites out T) (fun u =>
      WordsAt u out (zm (Matrix.of (scores X Y))) ∧ WordsAt u p (zm (Matrix.of X)) ∧
      WordsAt u q (zm (Matrix.of Y)) ∧ TileArgs p q out T d u) := by
  obtain ⟨_, path, result⟩ := tile_exact_when_active lay
    ⟨args, tableAt_iff_words.mpr xs, tableAt_iff_words.mpr ys⟩ hx hy
    (fun ht => accWidth_fits (lay.dim_bound ht) width)
  exact path.runs ⟨tableAt_iff_words.mp result.matrix, tableAt_iff_words.mp result.input.xs,
    tableAt_iff_words.mp result.input.ys, result.input.args⟩

#print axioms edge_from_memory
#print axioms tile_from_memory
#print axioms tile_from_memory_placed
#print axioms tile_words_run

end CVPRelease.Edge
