module

public import RSA.RAM.Lib.Matrix.Word

/-! Sequential runs over the logical view of the placed blocks. A schedule
specializes the iteration counts and offsets to the shape, while its
invariant describes the values produced by the actual RAM instructions. -/

public section

namespace RSA.RAM.Lib.Matrix

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.Machine.Primitives Compose

@[expose] def Kept (F : Set (Slot s)) (σ τ : Store s) : Prop := ∀ a ∉ F, τ a = σ a

namespace Kept

theorem refl (F : Set (Slot s)) (σ : Store s) : Kept F σ σ := fun _ _ => rfl

theorem trans {F : Set (Slot s)} {σ τ υ : Store s} (h : Kept F σ τ) (g : Kept F τ υ) :
    Kept F σ υ := fun a ha => (g a ha).trans (h a ha)

theorem mono {F G : Set (Slot s)} {σ τ : Store s} (h : Kept F σ τ) (sub : F ⊆ G) :
    Kept G σ τ := fun a ha => h a (fun hm => ha (sub hm))

theorem set {F : Set (Slot s)} {σ : Store s} {a : Slot s} (ha : a ∈ F) (z : ℤ) :
    Kept F σ (σ.set a z) :=
  fun b hb => Store.set_other (fun he : b = a => hb (he.symm ▸ ha)) z

end Kept

@[expose] def Job (l : Layout s) (w : Window) (t : Text) (ticks : ℕ)
    (F : Set (Slot s)) (σ : Store s) (post : Store s → Prop) : Prop :=
  ∀ m, l.Rep σ m →
    Runs w t m ticks l.writes (fun u => ∃ τ, l.Rep τ u ∧ Kept F σ τ ∧ post τ)

namespace Job

variable {l : Layout s} {w : Window} {σ : Store s} {F G : Set (Slot s)}
variable {t u : Text} {k j : ℕ} {P Q : Store s → Prop}

theorem exactRun {τ : Store s} (h : ∀ m, l.Rep σ m → Runs w t m k l.writes (l.Rep τ))
    (frame : Kept F σ τ) (value : P τ) : Job l w t k F σ P :=
  fun m rep => (h m rep).result (fun _ _ rp => ⟨τ, rp, frame, value⟩)

theorem mono (h : Job l w t k F σ P) (sub : F ⊆ G) (cost : k ≤ j)
    (value : ∀ τ, Kept F σ τ → P τ → Q τ) : Job l w t j G σ Q := by
  intro m rep
  exact (h m rep).mono Finset.Subset.rfl cost (fun _ _ ⟨τ, rp, fr, hp⟩ =>
    ⟨τ, rp, fr.mono sub, value τ fr hp⟩)

theorem result (h : Job l w t k F σ P) (value : ∀ τ, Kept F σ τ → P τ → Q τ) :
    Job l w t k F σ Q :=
  h.mono Set.Subset.rfl le_rfl value

theorem seq (h : Job l w t k F σ P)
    (next : ∀ τ, Kept F σ τ → P τ → Job l w u j F τ Q) :
    Job l w (.seq t u) (k+j) F σ Q := by
  intro m rep
  apply (h m rep).seq_same
  intro v _ ⟨τ, rv, keep, hv⟩
  exact (next τ keep hv v rv).result (fun _ _ ⟨υ, ru, fr, hu⟩ =>
    ⟨υ, ru, keep.trans fr, hu⟩)

theorem put (fit : l.Fits w) {a : Slot s} (ha : l.valid a) (write : a.port.writable)
    (mem : a ∈ F) (z : ℤ) (wide : bits z ≤ (w.env 0).width) :
    Job l w (putText a z) 4 F σ (fun τ => τ a = z) :=
  exactRun (fun _ rep => put_run fit rep a ha write z wide) (Kept.set mem z) (Store.set_same ..)

theorem z (fit : l.Fits w) (op : ZOp) {a b d : Slot s}
    (ha : l.valid a) (hb : l.valid b) (hd : l.valid d)
    (write : d.port.writable) (mem : d ∈ F)
    (wa : bits (σ a) ≤ (w.env 0).width) (wb : bits (σ b) ≤ (w.env 0).width)
    (wd : bits (op.val (σ a) (σ b)) ≤ (w.env 0).width) :
    Job l w (zText op a b d) 10 F σ (fun τ => τ d = op.val (σ a) (σ b)) :=
  exactRun (fun _ rep => z_run fit rep op ha hb hd write wa wb wd)
    (Kept.set mem _) (Store.set_same ..)

end Job

@[expose] def forText : (n : ℕ) → (Fin n → Text) → Text
  | 0, _ => .skip
  | n+1, body => .seq (forText n (body ∘ Fin.castSucc)) (body (Fin.last n))

end RSA.RAM.Lib.Matrix
