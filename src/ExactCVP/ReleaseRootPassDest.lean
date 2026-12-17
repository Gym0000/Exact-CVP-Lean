import ExactCVP.ReleaseRootPassCases

/-! The destination rank is the index in every later prefix of the same lane. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.RootPass

open Chronology
open Slots (Exact)
open Middle (Bases byHome slot)

variable {w : Window} {u B b k j n : ℕ} {p : Bases} {m v : Memory}
    {a : Layout u} {side : Fin u → Bool} {f : Fin u → ℕ}
    {i l x y : Fin u} {d e : Bool} {hs : List (Hit u)}

theorem dest_map (p : Bases) (a : Layout u) (side : Fin u → Bool)
    (x : Fin u) (d : Bool) (hk : k ≤ u) :
    (earlier a side k x d).map (dest p a side) =
      List.range' (base p x d) (earlier a side k x d).length := by
  induction k with
  | zero => simp [earlier]
  | succ k ih =>
    let i : Fin u := ⟨k,hk⟩
    have step := earlier_succ a side i x d
    change earlier a side (k+1) x d = _ at step
    rw [step]
    split
    · next yes =>
      obtain ⟨rfl,rfl⟩ := yes
      rw [List.map_append, ih (by omega), List.length_append]
      let l := used a side i
      let q := base p (a.addr i) (side i)
      change List.range' q l ++ [q+l] = List.range' q (l+1)
      rw [show [q+l] = List.range' (q+1*l) 1 by simp [List.range'_succ], List.range'_append]
    · exact ih (by omega)

theorem used_lt (a : Layout u) (side : Fin u → Bool) (i l : Fin u) (lt : i.val < l.val)
    (addr : a.addr i = a.addr l) (sd : side i = side l) : used a side i < used a side l := by
  have sub : List.Sublist ((List.finRange u).take (i.val+1)) ((List.finRange u).take l.val) := by
    have h := List.take_sublist (i.val+1) ((List.finRange u).take l.val)
    rwa [List.take_take,min_eq_left lt] at h
  have le : (earlier a side (i.val+1) (a.addr i) (side i)).length ≤ used a side l := by
    rw [addr,sd]
    exact (sub.filter _).length_le
  rw [earlier_succ,ite_eq_left ⟨rfl,rfl⟩,List.length_append] at le
  exact le

theorem dest_injective (r : Ranks a f) (p : Bases) (side : Fin u → Bool) :
    Function.Injective (dest p a side) := by
  intro i l eq
  obtain ⟨addr,sd,len⟩ := r.unique p (earlier_lt r.equal side i) (earlier_lt r.equal side l) eq
  change used a side i = used a side l at len
  rcases lt_trichotomy i.val l.val with lt | e | gt
  · exact False.elim ((used_lt a side i l lt addr sd).ne len)
  · exact Fin.ext e
  · exact False.elim ((used_lt a side l i gt addr.symm sd.symm).ne len.symm)

theorem stores_once (sp : Space w p u B) (r : Ranks a f) (side : Fin u → Bool) :
    (Middle.inRegion (p.tmp+2*u) (2*u) (schedule p a side B)).Nodup := by
  rw [(schedule_stores sp r side).1]
  exact List.Nodup.map (dest_injective r p side) (List.nodup_finRange u).take

/-- Recover the old occurrence from an oriented triple using the trigger bit. -/
def oldID (side : Fin u → Bool) (t : Hit u) := if side t.1 then t.2.1 else t.2.2

theorem old_make (side : Fin u → Bool) (i l : Fin u) :
    oldID side (Burst.make (side i) i l) = l := by
  cases h : side i <;> simp [Burst.make, oldID, h]

theorem take_range (q b n : ℕ) :
    (List.range' q n).take b = List.range' q (min b n) := by
  induction b generalizing q n with
  | zero => simp
  | succ b ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [List.range'_succ, List.take_succ_cons, ih, Nat.succ_min_succ, List.range'_succ]

/-- A clipped row contributes exactly its first b addresses. These are
the write addresses of the old IDs appearing in the emitted triples. -/
theorem hit_dest (p : Bases) (a : Layout u) (side : Fin u → Bool) (i : Fin u) (b : ℕ) :
    (hit a side i b).out.map (dest p a side ∘ oldID side) =
      List.range' (partner p a side i) (min b (row a side i).size) := by
  simp only [hit, rootStep, Burst.arrive_eq, Burst.visit_eq, other_bank,
    List.map_map, Function.comp_def, old_make, row_size]
  change ((earlier a side i.val (a.addr i) (!(side i))).take b).map (dest p a side) = _
  rw [List.map_take, dest_map p a side _ _ i.isLt.le, take_range]
  rfl

end CVPRelease.RootPass
