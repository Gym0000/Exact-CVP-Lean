import ExactCVP.ReleaseListInstall

/-!
# One bill for the cold list body

The PC here points at the first instruction of `ListSpine.cold`. The header
has its own charge. The bill is chosen before the state at that PC, so all
entries with the same descriptor use the same allowances.
-/
namespace CVPRelease.ColdConsumer

open LinftySVP.Algorithm (State Program)
open Spec (Basis)
open RootReturn (Data)
open ListInvoke (Bill)
open ListHeaders (Args View)

variable {m n H g a pc limit w time : ℕ} {D : Data m n} {P : Program}

/-- Numerical obligations for a single cold body, including its continuation.
The original forest uses exactly the entry witness used to price the spine. -/
structure Invoice (D : Data m n) (H g a pc : ℕ) (P : Program) (limit w time : ℕ) : Prop where
  charges : ∃ b : Bill,
    (∀ s : State, s.pc = pc → ∀ h : ListSpine.Entry D H g a s,
      ListSpine.Budget D H g a b.unit b.growth P s ∧
      ListSpine.RootBudget h P b.growth b.original b.extra) ∧
    ListSpine.ColdFee D H b.extra limit b.finish w pc ∧
    ListSpine.price D H g a b.unit b.growth pc + b.original + b.finish ≤ time

/-- Enlarging any of the three output allowances keeps the very same bill. -/
theorem Invoice.mono {limit' w' time' : ℕ} (paid : Invoice D H g a pc P limit w time)
    (space : limit ≤ limit') (digits : w ≤ w') (clock : time ≤ time') :
    Invoice D H g a pc P limit' w' time' := by
  obtain ⟨b,entry,finish,total⟩ := paid.charges
  refine ⟨b,entry,?_,total.trans clock⟩
  intro raw mem B F lo used hi
  obtain ⟨work,endp,width⟩ := finish raw mem B F lo used hi
  exact ⟨work,endp.trans space,width.trans digits⟩

/-- Exact conversion in both directions. No instruction at the splice is
charged twice, and the PC in every term on the list side advances by 19. -/
theorem invoice_iff (args : Args) (view : View) (B : Basis m n) (t : Fin m → ℚ) (s : State) :
    let D := ListInvoke.request args view B t s.mem
    Invoice D args.F view.columns args.cache (s.pc+19) P limit w time ↔
    ∃ b, ListInvoke.Rated b .direct args view B t s P ∧
      ListSpine.ColdFee D args.F b.extra limit b.finish w (s.pc+19) ∧
      ListInvoke.cost b .direct args view B t s ≤
        ListHeaders.price .direct m n args view s.pc + time := by
  intro D
  constructor
  · intro h
    obtain ⟨b,entry,tail,total⟩ := h.charges
    exact ⟨b,entry,tail,Nat.add_le_add_left total _⟩
  · rintro ⟨b,entry,tail,total⟩
    unfold ListInvoke.cost at total
    exact ⟨b,entry,tail,Nat.le_of_add_le_add_left total⟩

/-- Use an invoice directly at any placement of the fixed list body. The
only machine premises are those of the existing cold call. -/
theorem Invoice.call {s : State} (paid : Invoice D H g a s.pc P limit w time)
    (h : ListSpine.Entry D H g a s) (site : Guest.Placed P s.pc (ListSpine.cold s.pc)) :
    let ans := (ListSpine.issued D).map (CleanList.choose D.A D.t)
    ∃ μ, FlagImage.Stage P s time ans (ListSpine.Winner H limit w s) μ ∧
      μ.map (fun e => Edge.rowView e.state.mem (e.state.mem 217).toNat n) = ans := by
  obtain ⟨b,entry,tail,total⟩ := paid.charges
  obtain ⟨spine,original⟩ := entry s rfl h
  obtain ⟨μ,run,rows⟩ := ListSpine.cold_call ListInvoke.positioned h spine original tail site
  exact ⟨μ,⟨run.segment.weaken total,run.law,fun y hy =>
    ⟨(run.post y hy).1,(run.post y hy).2.trans (Nat.add_le_add_left total _)⟩⟩,rows⟩

#print axioms ListInvoke.direct
#print axioms ListSpine.cold
#print axioms Invoice
#print axioms Invoice.mono
#print axioms invoice_iff
#print axioms Invoice.call

end CVPRelease.ColdConsumer
