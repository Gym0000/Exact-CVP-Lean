import ExactCVP.ReleaseGroupReject
import ExactCVP.ReleaseRectPorts

/-!
# Recover the four older tables and both true projection widths
-/
namespace CVPRelease.GroupVisit
open LinftySVP.Algorithm (Program State Memory)
open GroupGate (Data Layout)
open GroupState (Store Room)
open GroupEngine (Budget)
open Spec (Basis Coeff)
open Edge (TableAt RowAt)
open RectPorts (Resident Below)
open Twice (selectPairs)
open RSA.RAM.Lib.Compose (mem_rg)
open LinftySVP.Algorithm.Structured (SameOutside)

variable {m n : ℕ}

def sources (D : Data m n) (a : D.Draw) : RectPorts.Sources :=
  ⟨D.rows,D.other,D.offset,(D.plan a).right.out⟩

def plan (D : Data m n) (a : D.Draw) (f : ℕ) (d : Coeff n) :=
  RectPorts.bank (sources D a) ((bases D a f).work (raw D a).length m)
    (GroupSlice.positions (raw D a) d).length m

theorem end_eq (D : Data m n) (a : D.Draw) (f : ℕ) (d : Coeff n) :
    (plan D a f d).free = fresh D a d f := by
  rw [plan,GroupSlice.positions_length];rfl

variable {D : Data m n} {a : D.Draw} {A : Basis m n} {t : Fin m → ℚ}
    {s z y v : State} {u : Memory} {P : Program} {x : Option (Coeff n)} {b : Budget}
    {step j f c i k bill : ℕ} {ds : List (Coeff n)} {d : Coeff n}

theorem layout (l : Layout D) (r : Room D b step) (hi : RectSetup.High (D.src a))
    (ok : D.Pass a) : Below (sources D a) (D.plan a).next D.u n D.v m := by
  have le := GroupState.before ok
  refine ⟨⟨hi.rows,l.rows.bound.trans le⟩,⟨hi.other,l.other.bound.trans le⟩,
    ⟨hi.shift,l.shift.bound.trans le⟩,?_⟩
  have bound := r.high.trans D.past.le
  constructor <;> simp only [sources,Data.plan,GroupBuild.plan,Data.src,Data.sources] <;> omega

theorem resident (l : Layout D) (r : Room D b step) (hi : RectSetup.High (D.src a))
    (h : Store D a P s A t b step ds c x z.mem j f) :
    Resident (sources D a) f D.C D.xs.get D.ys.get D.shift z.mem := by
  obtain ⟨old,k,o,preserved⟩ := h.source
  have before := layout l r hi h.accepted
  have data := o.output.input h.accepted
  have rows := o.output.built h.accepted
  have keep {base len : ℕ} (loc : RecoverRows.Region (D.plan a).next base len)
      (i : ℕ) (mem : i ∈ RSA.RAM.Lib.rg base len) : z.mem i = old.mem i := by
    have := loc.high
    have := loc.bound
    rw [mem_rg] at mem
    exact preserved i (.inr (by omega))
  have p := h.bank
  exact ⟨before.mono h.low,⟨p.ambient,p.savedRank,p.coeff,p.other,p.shift,p.second,p.scored⟩,
    RecoverRows.table_keep data.rows (keep before.coeff),
    RecoverRows.table_keep data.other (keep before.other),
    fun i => (keep before.shift _ (by rw [mem_rg];omega)).trans (data.shift i),
    RecoverRows.table_keep rows.other.out (keep before.scored)⟩

theorem after_load (l : Layout D) (r : Room D b step) (hi : RectSetup.High (D.src a))
    (h : Store D a P s A t b step ds c x z.mem j f)
    (ret : Loaded D a h.accepted P z y j f d k)
    (hy : 0 < D.v) :
    RectPorts.Live (plan D a f d) D.C ret.visit.group.arrays
      (RectSetup.rectangle D.C D.shift (selectPairs (raw D a) d) D.ys ret.visit.positive hy)
      D.shift y.mem := by
  have old := resident l r hi h
  have eq := end_eq D a f d
  have le : f ≤ (plan D a f d).free := eq.symm ▸ (next h.accepted d f).1
  have keep := ret.visit.saved
  have data := old.move (u:=y.mem) (fun i lo up => keep.caller i (by omega) up)
    (fun i lo up => keep.prior i (by omega) up) le
  apply RectPorts.from_group ret.visit.group ret.visit.positive hy data
  · have := r.high.trans h.free
    unfold DualDedup.rows DualDedup.positions GroupLoad.Bases.work
    simp only [bases];omega
  · change Guest.Clean (plan D a f d).free y.mem
    exact fun i big => (keep.future i big).trans (h.clean i (le.trans big))

theorem resume {p : RectSetup.Bank} {q w g r : ℕ} {C : Twice.Cleared m n}
    {X : RecoverRows.Arrays n q w g} {R : Twice.Tables n q w r}
    {h : Coeff n} {y v : Memory} (old : RectPorts.Live p C X R h y)
    (fr : SameOutside Debit.footprint y v) : RectPorts.Live p C X R h v := by
  have high (i : ℕ) (lo : 265 ≤ i) := fr i (by rw [Debit.mem_footprint];omega)
  refine ⟨old.space,⟨?_,?_⟩,old.represents,old.data.keep old.space (fun i lo _ => high i lo),
    fun i hi => (high i (old.space.high.trans hi)).trans (old.clean i hi)⟩
  · have a := old.args.caller
    cases a
    constructor <;> rw [fr _ (by rw [Debit.mem_footprint]; decide)] <;> assumption
  · have a := old.args.dual
    cases a
    constructor <;> rw [fr _ (by rw [Debit.mem_footprint]; decide)] <;> assumption

theorem ready (l : Layout D) (r : Room D b step) (hi : RectSetup.High (D.src a))
    (h : Store D a P s A t b step ds c x z.mem j f)
    (chk : Checked D a h.accepted P z v j f c d bill) (hy : 0 < D.v) :
    let C := D.C
    let ps := selectPairs (raw D a) d
    ∃ hp : 0 < ps.length, ∃ X : RecoverRows.Arrays n
        (Twice.keepRows (C.midRow D.shift) ps).length (Twice.keepRows C.diffRow ps).length D.u,
      RectPorts.Live (plan D a f d) C X (RectSetup.rectangle C D.shift ps D.ys hp hy)
        D.shift v.mem := by
  obtain ⟨y,k,ret,out⟩ := chk.trace
  exact ⟨ret.visit.positive,ret.visit.group.arrays,resume (after_load l r hi h ret hy) out.frame⟩

#print axioms end_eq
#print axioms resident
#print axioms ready
end CVPRelease.GroupVisit
