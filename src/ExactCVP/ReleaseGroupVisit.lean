import ExactCVP.ReleaseGroupLoop
import ExactCVP.ReleaseGroupLoad

/-! # Reconstructing each group from the saved arrays, after arbitrary earlier searches -/
namespace CVPRelease.GroupVisit
open LinftySVP.Algorithm (Program State Memory)
open GroupGate (Data Layout)
open GroupState (Store Room)
open GroupEngine (Budget)
open Spec (Basis Coeff)
open TileRows (chosen hashPairs)
open RSA.RAM.Lib.Compose (mem_rg)
open FlagImage (Local)

variable {m n : ℕ}

def bases (D : Data m n) (a : D.Draw) (f : ℕ) : GroupLoad.Bases :=
  {GroupLoad.ofPlan (D.plan a) with F := f}

abbrev raw (D : Data m n) (a : D.Draw) := hashPairs a D.xs

def ids (D : Data m n) (a : D.Draw) (h : D.Pass a) :
    LabelMaterial.Pairs (raw D a).length D.u := D.ids a ∘ Fin.cast (D.size a h).symm

variable {D : Data m n} {a : D.Draw} {A : Basis m n} {t : Fin m → ℚ}
    {s z y : State} {u : Memory} {P : Program} {x : Option (Coeff n)} {b : Budget}
    {step j f c i g : ℕ} {ds : List (Coeff n)} {d : Coeff n}

theorem shift (v : GroupLoad.Bases) (a : GroupLoad.Space v i g m) (le : v.F ≤ f) :
    GroupLoad.Space {v with F := f} i g m :=
  ⟨⟨a.sorted.high,a.sorted.bound.trans le⟩,⟨a.desc.high,a.desc.bound.trans le⟩,
   ⟨a.pairs.high,a.pairs.bound.trans le⟩,⟨a.mid.high,a.mid.bound.trans le⟩,
   ⟨a.delta.high,a.delta.bound.trans le⟩⟩

theorem high (r : Room D b step)
    (hit : i ∈ GroupSlice.sources ((bases D a f).slice (raw D a).length m)
      (raw D a).length (chosen (raw D a)).length m) : 265 ≤ i := by
  have h := r.high.trans D.past.le
  simp only [GroupSlice.sources,GroupLoad.Bases.slice,Finset.mem_union,mem_rg,bases,
    GroupLoad.ofPlan,Data.plan,GroupBuild.plan,Data.src,Data.sources] at hit
  omega

theorem entry (r : Room D b step) (l : Layout D)
    (h : Store D a P s A t b step ds c x u j f) :
    GroupLoad.Entry (bases D a f) j (raw D a) D.C D.xs.get D.shift (ids D a h.accepted) u := by
  obtain ⟨v,k,o,frame⟩ := h.source
  have core := o.output.built h.accepted
  have arrays := GroupLoad.Arrays.of_built core
    (GroupLoad.build_space (l.space a) (GroupBuild.groups_le ..))
  have atF : GroupLoad.Arrays (bases D a f) D.C D.xs.get D.shift (D.ids a) v.mem :=
    ⟨shift _ arrays.space h.low,arrays.mid,arrays.delta,arrays.pairs,arrays.sorted,arrays.desc⟩
  have data := atF.high_for (D.raw a h.accepted) (D.size a h.accepted).symm
  have old := arrays.high_for (D.raw a h.accepted) (D.size a h.accepted).symm
  refine ⟨data.transport ?_,?_⟩
  · intro i hit
    have lo := high (a:=a) (f:=f) r hit
    have hi := old.space.source (i:=i) hit
    exact frame i (.inr ⟨lo,hi.2⟩)
  · have p := h.bank
    exact ⟨p.ambient,p.count.trans (congrArg Nat.cast (D.size a h.accepted)),
      p.sorted,p.descriptors,p.pairs,p.mid,p.diff,p.index,p.free⟩

theorem key (h : Store D a P s A t b step (d::ds) c x u j f) :
    ∃ hj : j < (chosen (raw D a)).length, (chosen (raw D a))[j] = d := by
  have eq := h.suffix
  change d::ds = (chosen (raw D a)).drop j at eq
  have q := congrArg (fun l : List (Coeff n) => l[0]?) eq
  simp only [List.getElem?_cons_zero,List.getElem?_drop,Nat.add_zero] at q
  exact List.getElem?_eq_some_iff.mp q.symm

abbrev Loaded (D : Data m n) (a : D.Draw) (ok : D.Pass a)
    (P : Program) (z y : State) (j f : ℕ) (d : Coeff n) (k : ℕ) :=
  GroupLoad.Returned (bases D a f) j (raw D a) d D.C D.xs.get D.shift (ids D a ok) P z y k

theorem enter (r : Room D b step) (l : Layout D)
    (h : Store D a P s A t b step (d::ds) c x z.mem j f)
    (live : z.halted = false) (site : Guest.Placed P z.pc (GroupLoad.program z.pc)) :
    ∃ y k, Loaded D a h.accepted P z y j f d k ∧
      Local P z y (OnlineLimit.preparation (raw D a)
        (GroupLoad.fee (bases D a f) D.C D.xs.get D.shift (ids D a h.accepted) z.pc) d) := by
  obtain ⟨hj,eq⟩ := key h
  obtain ⟨y,k,call⟩ := GroupLoad.placed (entry r l h) hj live site
  rw [eq] at call
  have mem : y ∈ (LinftySVP.Algorithm.run P k z).support := by rw [call.path];simp
  exact ⟨y,k,call,⟨k,Nat.le_of_add_le_add_left ((PublicCopy.live_ticks mem call.live).trans
    call.priced),call.path⟩,call.priced,call.live⟩

#print axioms entry
#print axioms key
#print axioms enter
end CVPRelease.GroupVisit
