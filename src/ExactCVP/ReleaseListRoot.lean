import ExactCVP.ReleaseListRise
import ExactCVP.ReleaseOriginalCastStage

/-! # The complete conditional raw-root generator for a single list trial -/
namespace CVPRelease.ListSpine
open LinftySVP.Algorithm (State Memory Program)
open FlagImage (Local Stage)
open RootReturn (Data Kept Back)
open SpineLaw (Rows)
open ForestLoop (cursor)
open CVPRelease.Flow (Exit)
open CVP

def roots (pc : ℕ) := program pc ++ LayerTables.original (pc+5459)

theorem roots_length (pc : ℕ) : (roots pc).length = 9537 := by
  rw [roots,List.length_append,length,LayerTables.original_length]

variable {m n g a H unit grow extra work : ℕ} {D : Data m n} {s u v z : State} {P : Program}
    {C : children D} {raw : Rows n} {f ch : ℕ}

abbrev Source (D : Data m n) (f g ch a : ℕ) (C : children D) (u : State) :=
  OriginalCast.Input D.A D.t (variance D) D.d D.a f g ch a C u

theorem Ready.source (h : Ready D H g a grow s C u) :
    ∃ f ch, H+14 ≤ f ∧ f ≤ ceiling D H g a grow ∧ 265 ≤ ch ∧ Source D f g ch a C u := by
  obtain ⟨f,ch,lo,hi,high,ctx,d⟩ := h.data
  have pos := h.saved.inputs.valid
  have num : u.mem 171 = (D.x:ℤ) := d.num
  have den : u.mem 172 = (D.y:ℤ) := d.den
  refine ⟨f,ch,lo,hi,high,h.live,(OriginalCast.descriptor_iff ..).mpr d.input,
    d.ambient,d.base,d.count,?_,?_,?_,d.atCut,d.cols,?_,h.retained,ctx.high,ctx.base,d.layout,
    d.packed,h.cache,d.child,d.clean⟩
  · rw [num];exact_mod_cast pos.1
  · rw [den];exact_mod_cast pos.2
  · rw [num,den];rfl
  · rw [d.scale,h.cache.den];rfl

noncomputable def rawLaw (D : Data m n) :=
  GeneralForest.run RecPlan.fair D.d D.A D.t (variance D) D.a (ForestInput.count n 4) 6

structure Rooted (D : Data m n) (H extra : ℕ) (s : State) (xs : Rows n) (z : State) : Prop where
  pc : z.pc = s.pc+9537
  prior : Kept H s.mem z.mem
  give : ∃ B F, F ≤ H+extra ∧ Back D H B F xs z

theorem back (entry : Entry D H g a s) (ready : Ready D H g a grow s C u)
    (loc : u.pc = s.pc+5459) (low : H+14 ≤ f)
    (cap : f + OriginalCast.extra entry.split D.A D.t (variance D) D.a C ≤ H+extra)
    (out : OriginalCast.Output entry.split D.A D.t (variance D) D.a f C u raw z) :
    Rooted D H extra s raw z := by
  have saved := ready.saved.keep out.prior low out.saved
  have room := (Nat.add_le_add_left (Nat.mul_le_mul_right n out.size) _).trans out.low
  exact ⟨by rw [out.pc,loc],ready.prior.seq out.prior (by omega),
    _,cursor z,out.top.trans cap,saved,low.trans (OriginalCast.base_le ..),out.control.stored,
    out.control.ptr,out.free,out.control.table,room,out.clean,out.live⟩

def RootBudget (h : Entry D H g a s) (P : Program) (grow work extra : ℕ) : Prop :=
  ∀ C ∈ (law D).support, ∀ f ch, H+14 ≤ f →
    f ≤ ceiling D H g a grow → 265 ≤ ch → ch ≤ f →
    ∀ ctx : OriginalCast.Room h.split D.A (variance D) D.a f a C (seed D),
    OriginalCast.charge ctx D.t g ch P.length (s.pc+5459) ≤ work ∧
    f + OriginalCast.extra h.split D.A D.t (variance D) D.a C ≤ H+extra

/-- Equality as raw signed words matters here. A rational value alone
would allow arbitrarily expensive common multiples on the input ports. -/
theorem Ready.seed_eq (r : Ready D H g a grow s C u) : OriginalCast.seed u.mem = seed D := by
  obtain ⟨_,_,_,_,_,_,data⟩ := r.data
  rw [OriginalCast.seed,data.num,data.den]

theorem RootBudget.paid (h : Entry D H g a s) (rc : RootBudget h P grow work extra)
    (mem : C ∈ (law D).support) (loc : u.pc = s.pc+5459) (r : Ready D H g a grow s C u)
    (lo : H+14 ≤ f) (hi : f ≤ ceiling D H g a grow) (high : 265 ≤ ch)
    (source : Source D f g ch a C u) :
    OriginalCast.price h.split source P ≤ work ∧
      f + OriginalCast.extra h.split D.A D.t (variance D) D.a C ≤ H+extra := by
  have atMost : ch ≤ f := (Nat.le_add_right ..).trans source.layout.childEnd
  unfold OriginalCast.price
  generalize ctx : source.context h.split = witness
  have transfer (p : PickScan.Fraction) (eq : p = seed D)
      (v : OriginalCast.Room h.split D.A (variance D) D.a f a C p) :
      OriginalCast.charge v D.t g ch P.length u.pc ≤ work ∧
        f + OriginalCast.extra h.split D.A D.t (variance D) D.a C ≤ H+extra := by
    subst p
    rw [loc]
    exact rc C mem f ch lo hi high atMost v
  exact transfer _ r.seed_eq witness

theorem generate (move : AuxRequest.Positioned) (h : Entry D H g a s)
    (fee : Budget D H g a unit grow P s) (rc : RootBudget h P grow work extra)
    (site : Guest.Placed P s.pc (roots s.pc)) :
    ∃ μ, Stage P s (price D H g a unit grow s.pc + work) (rawLaw D)
      (Rooted D H extra s) μ ∧
      μ.map (fun e => AppendRoots.readback n e.state.mem) = rawLaw D := by
  unfold roots at site
  obtain ⟨ν,spine,_⟩ := run move h fee (Compile.placed_left site)
  have tail := Compile.placed_right site
  rw [length] at tail
  obtain ⟨μ,paid⟩ := spine.follow (c:=work) (after:=Rooted D H extra s)
    (OriginalCast.law h.split D.A D.t (variance D) D.a) (by
      intro e he ready
      obtain ⟨f,ch,lo,hi,high,source⟩ := ready.2.source
      have mem : e.value ∈ (law D).support := by
        rw [← spine.law]
        exact (PMF.mem_support_map_iff ..).mpr ⟨_,he,rfl⟩
      obtain ⟨le,cap⟩ := rc.paid h mem ready.1 ready.2 lo hi high source
      have here : Guest.Placed P e.state.pc (LayerTables.original e.state.pc) := by
        rw [ready.1];exact tail
      obtain ⟨η,forest,_⟩ := OriginalCast.execute h.positive h.split h.full source here
      refine ⟨η,forest.segment.weaken le,forest.law,?_⟩
      intro r hr
      obtain ⟨out,time⟩ := forest.post r hr
      exact ⟨back h ready.2 ready.1 lo cap out,time.trans (Nat.add_le_add_left le _)⟩)
  have eq : (law D).bind (OriginalCast.law h.split D.A D.t (variance D) D.a) = rawLaw D :=
    OriginalCast.bind_eq h.split D.A D.t (variance D) D.a
  rw [eq] at paid
  refine ⟨μ,paid,Eq.trans ?_ paid.law⟩
  apply CVPRelease.Repeat.map_on
  intro e he
  obtain ⟨_,_,_,r⟩ := (paid.post e he).1.give
  exact r.read

#print axioms roots
#print axioms roots_length
#print axioms Ready.source
#print axioms back
#print axioms Ready.seed_eq
#print axioms RootBudget.paid
#print axioms generate
end CVPRelease.ListSpine
