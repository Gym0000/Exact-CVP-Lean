import ExactCVP.ReleaseDualDedupProvenance

/-! # Empty input, zero stride, and unused capacity -/

namespace CVPRelease.DualDedup

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Split (IntTable)
open DedupPayload (autoDedup dataWidth autoTicksFor autoRate)
open LabelMaterial (Pairs IdsAt idTable mids deltas)
open Edge (TableAt FitsTable)

variable {W : Window} {x y p F r m u n a k : ℕ} {s v z : Memory}
  {X Y : IntTable r m} {D : IntTable r 2}

/-- No suffix of an output allocation is used for sorting or for the next pass. -/
def Tails (F : ℕ) {r m : ℕ} (X : IntTable r m) (s v : Memory) : Prop :=
  (∀ i, (kept X).length*m ≤ i → i < r*m → v (rows F r+i) = s (rows F r+i)) ∧
  ∀ i, (kept X).length*2 ≤ i → i < r*2 → v (payload F r m+i) = s (payload F r m+i)

theorem tails_of_frame (F : ℕ) (X : IntTable r m)
    (keep : ∀ i, F ≤ i → i < advance F r m → i ∉ touched F X → v i = s i) :
    Tails F X s v := by
  have := Nat.mul_le_mul_right m (kept_le X)
  constructor
  · intro i lo hi
    apply keep <;> simp only [mem_touched, advance, payload, rows, positions] <;> omega
  · intro i lo hi
    apply keep <;> simp only [mem_touched, advance, payload, rows, positions] <;> omega

theorem Preserved.tails (fr : Preserved F X Y s v) (hi : 256 < F) :
    Tails F X s v ∧ Tails (advance F r m) Y s v := by
  have le := le_advance F r m
  exact ⟨tails_of_frame _ _ fun i lo up miss => fr.high i (hi.trans_le lo) miss
    (fun e => up.not_ge (touched_bounds e).1),
    tails_of_frame _ _ fun i lo _ miss => fr.high i (hi.trans_le (le.trans lo))
      (fun e => (touched_bounds e).2.not_ge lo) miss⟩

theorem empty_ticks (X Y : IntTable 0 m) : ticks X Y = 193+54*m := by
  have eq (T : IntTable 0 m) : passTicks T = 7+(83+27*m) := by
    have zero : (kept T).length = 0 := Nat.eq_zero_of_le_zero (kept_le T)
    rw [passTicks, zero, DedupPayload.dataWidth_empty]
    change 7 + DedupPayload.autoTicks 0 m 0 = _
    rw [DedupPayload.autoTicks_formula]
    ring
  rw [ticks, eq, eq]
  omega

/-- With zero records, no address above control is touched, even when the
column count is much larger than every base address. -/
theorem empty_run (l : Layout x y p F 0 m) (args : Args x y p F 0 m s) :
    let X := Edge.tableView s x 0 m
    let Y := Edge.tableView s y 0 m
    let D := Edge.tableView s p 0 2
    Runs (window F X Y D) dualDedup s (193+54*m) (writes x y F X Y)
      (fun v => Result F X Y D v ∧ v 235 = 0 ∧ v 22 = 0 ∧ v 234 = (F : ℤ) ∧
        ∀ a, 256 < a → v a = s a) := by
  have path := from_memory l args
  dsimp only at path
  rw [empty_ticks] at path
  apply path.result
  intro v fr out
  have keep := preserved l.high fr
  have eq : finish F 0 m = F := by simp [finish_eq]
  refine ⟨out, out.w.count, out.z.count, by rw [out.next, eq], ?_⟩
  intro a hi
  rcases lt_or_ge a F with lt | ge
  · exact keep.prior a hi lt
  · exact keep.future a (eq.symm ▸ ge)

theorem zero_kept (X : IntTable (r+1) 0) : kept X = [Fin.last r] :=
  StableLast.lastIDs_constant (fun i =>
    (PackRows.keys_eq_iff (DedupPayload.dataWidth_fits X) i _).mpr (funext fun e => Fin.elim0 e))

theorem Dense.zero {X : IntTable (r+1) 0} {ids : Pairs (r+1) u}
    (out : Dense F X (idTable ids) v) :
    v (positions F (r+1)) = (r : ℤ) ∧
    v (payload F (r+1) 0) = ((ids (Fin.last r)).1.val : ℤ) ∧
    v (payload F (r+1) 0+1) = ((ids (Fin.last r)).2.val : ℤ) := by
  have pos := out.pos
  have pair := out.typed
  rw [zero_kept] at pos pair
  exact ⟨pos ⟨0, by simp⟩, pair ⟨0, by simp⟩⟩

/-- Both ID arrays contain the final pair. Neither pass requires an address
for a single coordinate word when m = 0. -/
theorem zero_columns {ids : Pairs (r+1) u} (l : Layout x y p F (r+1) 0)
    (args : Args x y p F (r+1) 0 s) (pairs : IdsAt s p ids) :
    let X : IntTable (r+1) 0 := 0
    let G := advance F (r+1) 0
    let q := ids (Fin.last r)
    Runs (window F X X (idTable ids)) dualDedup s (ticks X X) (writes x y F X X)
      (fun v => v 235 = 1 ∧ v 22 = 1 ∧ v 234 = ((F+10*(r+1) : ℕ) : ℤ) ∧
        v (positions F (r+1)) = (r : ℤ) ∧ v (positions G (r+1)) = (r : ℤ) ∧
        v (payload F (r+1) 0) = (q.1.val : ℤ) ∧ v (payload F (r+1) 0+1) = (q.2.val : ℤ) ∧
        v (payload G (r+1) 0) = (q.1.val : ℤ) ∧ v (payload G (r+1) 0+1) = (q.2.val : ℤ) ∧
        Tails F X s v ∧ Tails G X s v) := by
  intro X G q
  have h : Input x y p F X X (idTable ids) s :=
    ⟨args, fun _ e => Fin.elim0 e, fun _ e => Fin.elim0 e, DedupPayload.ids_table.mp pairs⟩
  apply (runs l h).result
  intro v fr out
  have wc := out.w.count
  have zc := out.z.count
  rw [zero_kept] at wc zc
  obtain ⟨px, lx, rx⟩ := out.mid.zero
  obtain ⟨py, ly, ry⟩ := out.delta.zero
  exact ⟨wc, zc, by simp [out.next, finish_eq], px, py, lx, rx, ly, ry,
    (preserved l.high fr).tails l.high⟩

#print axioms tails_of_frame
#print axioms Preserved.tails
#print axioms empty_ticks
#print axioms empty_run
#print axioms zero_kept
#print axioms Dense.zero
#print axioms zero_columns

end CVPRelease.DualDedup
