import ExactCVP.ReleaseOriginalCastPrefix

/-!
# Exact decomposition at the deterministic return

A single distribution of exits witnesses both calls. The original call
adds the measured duration of the prefix to each switch duration, leaving
the state and the typed root bank unchanged.
-/
namespace CVPRelease.OriginalCast

open LinftySVP.Algorithm (Program State run)
open LinftySVP.Layered.Main (Window)
open Spec (Basis)
open SpineLaw (Rows rank)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)

variable {m n d a f g ch G k : ℕ} {B : Basis m n} {t : Fin m → ℚ} {q : ℚ}
    {C : Rows (rank B q)} {s z : State} {P : Program} {hd : 15*d ≤ n}
    {w : Window} {h : Input B t q d a f g ch G C s}

noncomputable def switchPrice (hd : 15*d ≤ n) (h : Input B t q d a f g ch G C s)
    (P : Program) (pc : ℕ) :=
  let e := widen hd
  let ctx := h.context hd
  let ports := LayerTables.ports (args B q d a f) (seed s.mem) G
    (child e B q C).length m (cut e B q) ctx
  ForestSwitch.price (request ctx) (basis e B) t q (child e B q C) true ports P.length pc

theorem Prefix.price_eq (r : Prefix hd h w k z) (P : Program) :
    price hd h P = prefixPrice (h.context hd) t g ch s.pc + switchPrice hd h P z.pc := by
  rw [r.pc]
  rfl

theorem prepend_exact {α : Type} {v : PMF α} {post : α → State → Prop}
    {ν : PMF (Exit α)} {b c : ℕ} (st : Stage P z c v post ν)
    (ret : run P k s = PMF.pure z) (le : k ≤ b) (time : z.time ≤ s.time+b) :
    Stage P s (b+c) v post (ν.map (Exit.after k)) := by
  refine ⟨(st.segment.prepend ret).weaken (Nat.add_le_add_right le _),?_,?_⟩
  · rw [PMF.map_comp]
    exact st.law
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    obtain ⟨out,paid⟩ := st.post x hx
    exact ⟨out,(paid.trans (Nat.add_le_add_right time _)).trans_eq (Nat.add_assoc ..)⟩

theorem Prefix.coupled (r : Prefix hd h w k z)
    (hn : 0 < n) (full : LinearIndependent ℚ B.col)
    (site : Guest.Placed P s.pc (LayerTables.original s.pc)) :
    let ans := law hd B t q a C
    let out := Output hd B t q a f C s
    ∃ ν, Stage P z (switchPrice hd h P z.pc) ans out ν ∧
      Stage P s (price hd h P) ans out (ν.map (Exit.after k)) ∧
      ν.map (fun y => AppendRoots.readback n y.state.mem) = ans ∧
      (ν.map (Exit.after k)).map (fun y => AppendRoots.readback n y.state.mem) = ans := by
  intro ans out
  let e := widen hd
  let ctx := h.context hd
  let arg := request ctx
  obtain ⟨ret,pc,live,tail,_,time,_⟩ := r.placed site
  have valid := (h.feed hn hd).valid
  have idx := index_eq e B q
  have high : 265 ≤ arg.f := h.high.trans ((base_le B q C f).trans_eq (base_eq ctx).symm)
  have rows := r.link.ready ctx (represents e B t) (full_cast e full)
    (canonical e B t) valid h.positive h.value idx
  obtain ⟨μ,st,_⟩ := ForestSwitch.execute (x := arg) (A := basis e B) (t := t) (Q := q)
    valid idx (child e B q C) high r.link.input r.link.clean r.link.fixed.1 rows live tail
  have done : ForestSwitch.exitPC true z.pc = s.pc+4078 := by
    rw [ForestSwitch.end_eq,ForestSwitch.length,pc]
    rfl
  have post : ∀ xs v, ForestLoop.AtPC (ForestLoop.Batch.fromArgs arg) z.mem
      (ForestSwitch.step arg (basis e B) t q (child e B q C))
      (ForestSwitch.exitPC true z.pc) 0 xs v → out (roots e xs) v :=
    fun _ _ ready => finish (h := ctx) ⟨ready.1.trans done,z,r.link,ready.2⟩
  have sub : Stage P z (switchPrice hd h P z.pc) ans out
      (μ.map (fun y => Exit.mk (roots e y.value) y.state y.ticks)) :=
    relabel st (roots e) post
  have both := prepend_exact sub ret r.bound time
  rw [← r.price_eq P] at both
  exact ⟨_,sub,both,observe sub fun _ _ o => o.read,observe both fun _ _ o => o.read⟩

#print axioms Prefix.price_eq
#print axioms Prefix.coupled
end CVPRelease.OriginalCast
