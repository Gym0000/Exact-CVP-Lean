import ExactCVP.ReleaseHotFrames
import ExactCVP.ReleaseListInstall

/-!
# A left LIST must leave room for a complete right LIST

Reserve the second allocation before running the first body. After the
first return forget the surplus only in the generic control proof. Keep
the stronger bound on the same physical branch used to launch the right
body.
-/
namespace CVPRelease.HotPair
open LinftySVP.Algorithm (State Memory Program addressBits)
open HotFrames
open FlagImage (Stage)
open CVPRelease.Flow (Exit)
open Spec (Coeff)

variable {n m F H q w B C k k' : ℕ} {s a t : State} {u : Memory}
    {tag : Coeff n} {xs : Rows n} {p r : PMF (Rows n)}
    {P : Program} {L R : Slot} {μ ν : PMF (Exit (Rows n))}

theorem relax (h : ArrayAt F H k xs u) (le : k' ≤ k) : ArrayAt F H k' xs u :=
  ⟨h.count,h.pointer,h.frontier,h.low,h.room,(Nat.add_le_add_left le _).trans h.bound,
    h.rows,h.clean⟩

theorem shrink (h : Call left L P s F H k w B p a μ ν) (le : k' ≤ k) :
    Call left L P s F H k' w B p a μ ν := by
  refine ⟨h.pre,h.start,h.site,⟨h.inner.segment,h.inner.law,?_⟩,
    ⟨h.stage.segment,h.stage.law,?_⟩,h.trace⟩
  · intro e he
    obtain ⟨b,c⟩ := h.inner.post e he
    exact ⟨⟨b.live,b.pc,b.kept,relax b.array le⟩,c⟩
  · intro e he
    obtain ⟨b,c⟩ := h.stage.post e he
    exact ⟨⟨b.live,b.pc,b.back.toProtected,relax b.back.array le,b.back.cursor,
      b.back.published,b.back.restored⟩,c⟩

def First (L : Slot) (P : Program) (s : State) (m F H q B k : ℕ)
    (tag : Coeff n) (p : PMF (Rows n)) : Prop :=
  ∀ a : State, a.halted = false → a.pc = s.pc+61 → LeftStart m F q tag s.mem a.mem →
    Guest.Placed P a.pc (L a.pc) →
    ∃ μ, Stage P a B p (Return L a (F+18) H (8+k)) μ

def Second (L R : Slot) (P : Program) (s : State) (m F H q C k : ℕ)
    (tag : Coeff n) (r : PMF (Rows n)) : Prop :=
  ∀ (G : ℕ) (xs : Rows n) (b : State), F+18 ≤ G → G+8+k ≤ H →
    b.halted = false → b.pc = rightPC L s.pc → RightStart m F G q tag s.mem xs b.mem →
    Guest.Placed P b.pc (R b.pc) →
    ∃ φ, Stage P b C r (Return R b (G+8) H 0) φ

theorem execute (input : Input m F q tag s.mem) (pos : 0 < n) (room : F+18 ≤ H)
    (fit : Fits left w s.mem) (wide : addressBits H ≤ w) (live : s.halted = false)
    (here : Guest.Placed P s.pc (program L R s.pc))
    (first : First L P s m F H q B k tag p)
    (second : Second L R P s m F H q C k tag r) :
    ∃ ρ, Execution L R P s m F H q w B C tag p r ρ := by
  obtain ⟨one,two⟩ := HotFrames.split here
  obtain ⟨a,μ,ν,strong⟩ := wrapper_stage (slot:=L) (k:=8+k) (B:=B) (p:=p)
    left_legal input.entry room fit wide live one (by
      intro a pre start site
      exact first a pre.live (by rw [pre.next,lengths.1]) (left_start input start) site)
  have l := shrink strong (Nat.le_add_right 8 k)
  obtain ⟨next,ok⟩ := Adaptive.select_on ν
    (fun x σ => ∃ b φ, Call right R P x.state (free x.state.mem) H 0 w C r b φ σ) (by
      intro x hx
      have e := (l.stage.post x hx).1
      have bound := (strong.stage.post x hx).1.back.array.bound
      have high : F+18 ≤ free x.state.mem := e.back.array.le
      rw [← e.pc] at two
      obtain ⟨b',φ,σ,path⟩ := wrapper_stage (k:=0) (B:=C) (p:=r) right_legal (e.back.entry input.entry.high) e.back.array.bound
        (e.back.fits pos fit wide) wide e.live two (by
          intro b pre start site
          have pc : b.pc = rightPC L s.pc :=
            pre.next.trans ((congrArg right.startPC e.pc).trans (pcs L R s.pc).2.2.1)
          exact second _ _ b high (by rw [Nat.add_assoc];exact bound) pre.live pc
            (right_start input e.back start) site)
      exact ⟨σ,b',φ,path⟩)
  exact ⟨_,combine input l ok⟩

theorem handback {v : ListHeaders.Variant} {limit : ℕ}
    (h : ListInvoke.ListReturn v F limit s xs t) (lo : 265 ≤ F)
    (room : limit+k ≤ H) : Return (ListInvoke.warm v) s F H k xs t := by
  obtain ⟨ptr,G,p,g,b,_,bound,cap,cells,clean⟩ := h.data
  have bp : base t.mem = ptr := by rw [base,p,Int.toNat_natCast]
  have fg : free t.mem = G := by rw [free,g,Int.toNat_natCast]
  refine ⟨h.live,h.pc,⟨h.prior 257 le_rfl (by omega),fun _ a b => h.prior _ (by omega) b⟩,
    h.count,by rw [bp];exact p,by rw [fg];exact g,by rw [bp];omega,
    by rw [bp,fg];exact bound,by rw [fg];omega,by rw [bp];exact cells,by rw [fg];exact clean⟩

#print axioms relax
#print axioms shrink
#print axioms execute
#print axioms handback
end CVPRelease.HotPair
