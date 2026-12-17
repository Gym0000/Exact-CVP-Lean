import ExactCVP.ReleaseRouteKeysRAMJoin

/-! # Agreement with the release events when the path words encode records -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, bits → mag, addressBits → addrBits

namespace CVPRelease.RouteKeysRAM

open CVP CVP.BinaryFiber CVP.IntegerAveraging

open CVP.PairStream

variable {a : Table} {v : Mem} {N b : ℕ} {i t : Fin a.u}

/-- Recover the release comparison number directly from the resident word. -/
theorem Result.record (h : Result a v) (i : Fin a.u) (x : Record N (Vec a.n))
    (value : a.X i = x.value) (depth : a.j = x.inner.length) (path : a.R i = RouteWord.route x) :
    v (a.keys+i.val) = (RouteWord.number a.M (Shear.order a.d a.m) x : ℤ) := by
  rw [h.keysAt i]
  unfold Table.key Table.vector Table.w
  rw [depth,path,value]
  rfl

theorem Result.same_group (h : Result a v) (i t : Fin a.u) :
    v (a.keys+i.val) = v (a.keys+t.val) ↔
      RouteWord.label (a.R i) = RouteWord.label (a.R t) ∧ a.vector i = a.vector t := by
  rw [h.keysAt i,h.keysAt t,Int.ofNat_inj,a.collision]

/-- Equality of two physical words agrees with the full middle bucket,
including every unconsumed digit. The current side remains separate. -/
theorem Result.middle_group (h : Result a v) (i t : Fin a.u)
    (r c s e : Digit N) (ds es : List (Digit N))
    (di : a.j = ds.length+1) (dt : a.j = es.length+1)
    (pi : a.R i = RouteWord.route (Record.mk r (c::ds) (a.X i)))
    (pt : a.R t = RouteWord.route (Record.mk s (e::es) (a.X t))) :
    (v (a.keys+i.val) = v (a.keys+t.val) ↔
      (enter (RouteKey.rowRules a.M (Shear.order a.d a.m)) r c ds (a.X i)).1 =
      (enter (RouteKey.rowRules a.M (Shear.order a.d a.m)) s e es (a.X t)).1) ∧
    v (a.flags+i.val) = (c.2.toNat : ℤ) ∧ v (a.flags+t.val) = (e.2.toNat : ℤ) := by
  have ki := h.record i ⟨r,c::ds,a.X i⟩ rfl di pi
  have kt := h.record t ⟨s,e::es,a.X t⟩ rfl dt pt
  rw [ki,kt,Int.ofNat_inj,h.flagsAt i,h.flagsAt t]
  refine ⟨RouteWord.middle _ _ _ _ _ _ _ _ (by omega) _ _,?_,?_⟩
  · simp only [Table.side,pi]
    exact congrArg (fun b : Bool => (b.toNat : ℤ)) (RouteWord.split c (ds ++ [r])).2
  · simp only [Table.side,pt]
    exact congrArg (fun b : Bool => (b.toNat : ℤ)) (RouteWord.split e (es ++ [s])).2

/-- At the root both the group and raw side are those of the root digit. -/
theorem Result.root_group (h : Result a v) (hj : a.j = 0) (i t : Fin a.u)
    (r s : Digit N) (pi : a.R i = RouteWord.route (Record.mk r [] (a.X i)))
    (pt : a.R t = RouteWord.route (Record.mk s [] (a.X t))) :
    (v (a.keys+i.val) = v (a.keys+t.val) ↔
      (direct (RouteKey.rowRules a.M (Shear.order a.d a.m)) ⟨r,[],a.X i⟩).1 =
      (direct (RouteKey.rowRules a.M (Shear.order a.d a.m)) ⟨s,[],a.X t⟩).1) ∧
    v (a.flags+i.val) = (r.2.toNat : ℤ) ∧ v (a.flags+t.val) = (s.2.toNat : ℤ) := by
  have ki := h.record i ⟨r,[],a.X i⟩ rfl hj pi
  have kt := h.record t ⟨s,[],a.X t⟩ rfl hj pt
  rw [ki,kt,Int.ofNat_inj,h.flagsAt i,h.flagsAt t]
  simp only [Table.side,pi,pt,
    (RouteWord.root_digit r (a.X i)).2.1,(RouteWord.root_digit s (a.X t)).2.1]
  exact ⟨RouteWord.root ..,trivial,trivial⟩

/-- When the level has the release group count and fits the depth cap,
even the measured radix counter satisfies the release bit bound. -/
theorem Table.route_width (xs : Fin a.u → Record (Front.groups b) (Vec a.n))
    (paths : ∀ i, a.R i = RouteWord.route (xs i))
    (depth : ∀ i, (xs i).inner.length = a.j) (cap : a.j ≤ b) :
    a.radixBits ≤ (RouteKey.residueBits a.j+1)*a.n + (b+1)*(2*(b+1)+1) := by
  apply Nat.add_le_add_left
  apply a.pathBits_le
  intro k
  rw [paths k]
  exact RouteWord.bits (xs k) ((depth k).le.trans cap)

end CVPRelease.RouteKeysRAM
