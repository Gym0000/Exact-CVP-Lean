import ExactCVP.ReleaseSlotsBlocks

/-! A row is consumed once. The selected start is written to exactly the
current identifier's word, with the two source arrays protected throughout. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Slots

variable {w : Window} {u src dst out k j a p : ℕ} {f : Fin u → ℕ}
variable {m v : Memory} {ys : List (Fin u)} {i : Fin u}

/-- The previous key and its first offset suffice to continue a partial scan. -/
structure StateAt (src dst out : ℕ) (f : Fin u → ℕ) (ys : List (Fin u))
    (k j : ℕ) (s : Memory) : Prop where
  data : Groups.Input s src dst out f ys
  pos : Groups.Position k j s
  last : ∃ p a, Previous f ys k p a ∧ s 26 = (p : ℤ) ∧ s 28 = (a : ℤ)

theorem ctrl_mem : ctl ∈ Radix.motion := by simp [Radix.motion]

theorem StateAt.ctrl (s : StateAt src dst out f ys k j m)
    (lay : Layout w src dst out f) (ord : Ordered f ys) :
    StateAt src dst out f ys k j (m.update ctl 1) := by
  have fr := (SameOutside.refl Radix.motion m).update ctrl_mem (1 : ℤ)
  obtain ⟨p,a,prev,key,start⟩ := s.last
  refine ⟨save_input lay ord.length s.data (fr.mono (Finset.Subset.trans
    Finset.subset_union_left regs_sub)), ?_, p, a, prev, ?_, ?_⟩
  · constructor <;> simp [Finsupp.update_apply, show ctl = 256 from rfl,
      s.pos.idx, s.pos.rem, s.pos.unit]
  · simp [Finsupp.update_apply, show ctl = 256 from rfl, key]
  · simp [Finsupp.update_apply, show ctl = 256 from rfl, start]

def visitWrites (out : ℕ) (i : Fin u) : Finset ℕ := insert (out+i.val) Radix.auxRegs

theorem visit_sub : visitWrites out i ⊆ touch out i :=
  Finset.insert_subset_insert _ Finset.subset_union_right

theorem aux_sub {x n : ℕ} (lo : 24 ≤ x) (hi : x+n ≤ 30) :
    rg x n ⊆ visitWrites out i :=
  (rg_subset lo hi).trans (Finset.subset_insert _ _)

theorem visit_exact (lay : Layout w src dst out f) (ord : Ordered f ys)
    (hk : k < ys.length) (s : StateAt src dst out f ys k j m) :
    Exact w visit m 12 (visitWrites out ys[k])
      (fun v => v 26 = (f ys[k] : ℤ) ∧ v 28 = (home f ys[k] : ℤ) ∧
        v (out+ys[k].val) = (home f ys[k] : ℤ)) := by
  have high := lay.high
  have lim := hk.trans_le (ord.length.le.trans lay.count)
  obtain ⟨p,a,prev,old,start⟩ := s.last
  obtain ⟨le,ha,first⟩ := prev.advance ord hk
  refine (fetch_exact lay ord.length s.data hk s.pos.idx).seq (j := 3+(3+2))
    (aux_sub (by decide) (by decide)) ?_
  rintro v fr ⟨id,key⟩
  have old' := (fr _ (by simp)).trans old
  refine (changeKey_exact lay.room (lay.keyWidth _) le old' key).seq (j := 3+2)
    (aux_sub (by decide) (by decide)) ?_
  rintro z fz ⟨newKey,flag⟩
  have idx := (fz _ (by simp)).trans ((fr _ (by simp)).trans s.pos.idx)
  have start' := (fz _ (by simp)).trans ((fr _ (by simp)).trans start)
  refine (selectStart_exact lay.room lim ha idx start' flag).seq (j := 2)
    (aux_sub (by decide) (by decide)) ?_
  intro q fq offset
  rw [← first] at offset
  have ptr := (fq _ (by simp)).trans ((fz _ (by simp)).trans ((fr _ (by simp)).trans s.data.table))
  have id' := (fq _ (by simp)).trans ((fz _ (by simp)).trans id)
  refine (put_exact high lay.bound (home_lt _ _) ptr id' offset).mono ?_ ?_
  · simp [visitWrites, Finset.insert_subset_iff, Radix.auxRegs]
  · intro r fz' slot
    have keep (x : ℕ) (lo : 26 ≤ x) (hi : x ≤ 28) : r x = q x :=
      fz' _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
    exact ⟨(keep _ (by decide) (by decide)).trans ((fq _ (by simp)).trans newKey),
      (keep _ (by decide) (by decide)).trans offset, slot⟩

theorem round_exact (lay : Layout w src dst out f) (ord : Ordered f ys)
    (hk : k < ys.length) (hj : j < u) (s : StateAt src dst out f ys k (j+1) m) :
    Exact w round m 14 (touch out ys[k])
      (fun v => StateAt src dst out f ys (k+1) j v ∧
        v (out+ys[k].val) = (home f ys[k] : ℤ)) := by
  have high := lay.high
  have motion : Radix.motion ⊆ touch out ys[k] :=
    Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert _ _)
  refine (visit_exact lay ord hk s).seq (j := 2) visit_sub ?_
  rintro v fr ⟨key, start, slot⟩
  have pos := s.pos.keep fr (by
    intro x hx
    simp only [visitWrites, Finset.mem_insert, Radix.auxRegs, mem_rg]
    omega)
  have lim := hk.trans_le (ord.length.le.trans lay.count)
  refine (next_exact lay.room lim (hj.trans_le lay.count) pos).mono motion ?_
  intro z fz next
  have frame := (fr.mono visit_sub).trans (fz.mono motion)
  have keep (x : ℕ) (lo : 24 ≤ x) (ne : x ≠ 256) : z x = v x :=
    fz _ (by
      simp only [Radix.motion, Finset.mem_insert, Finset.mem_singleton, show ctl = 256 from rfl]
      omega)
  exact ⟨⟨save_input lay ord.length s.data (frame.mono touch_sub), next,
    _, _, .row hk, (keep _ (by decide) (by decide)).trans key,
    (keep _ (by decide) (by decide)).trans start⟩, (keep _ (by omega) (by omega)).trans slot⟩

end CVPRelease.Slots
