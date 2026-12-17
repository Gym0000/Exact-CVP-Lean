import ExactCVP.ReleaseListInvoke
import ExactCVP.ReleaseListPosition

/-! # A single fixed program for every projected rank and both table counts -/
namespace CVPRelease.ListInvoke
open LinftySVP.Algorithm (State Memory Program)
open ListHeaders (Args Variant View)
open FlagImage (Local Stage)
open Spec (Basis Coeff)
open RootReturn (Data Kept)
open SpineLaw (Rows)

def direct (pc : ℕ) := ListHeaders.code .direct pc ++ ListSpine.cold (pc+19)
def warm (v : Variant) (pc : ℕ) :=
  ListHeaders.code v pc ++ ListSpine.hot (pc+ListHeaders.ticks v)

theorem direct_length (pc : ℕ) : (direct pc).length = 10542 := by
  rw [direct,List.length_append,ListHeaders.length,ListSpine.cold_length];rfl

theorem warm_length (v : Variant) (pc : ℕ) :
    (warm v pc).length = ListHeaders.ticks v+10373 := by
  rw [warm,List.length_append,ListHeaders.length,ListSpine.hot_length]

variable {m n : ℕ} {a : Args} {d : View} {v : Variant}
    {B : Basis m n} {t₀ t : Fin m → ℚ} {s u z : State} {P : Program}

/-- All five bounds refer to numerical expressions for the fixed program.
The two allocation allowances concern different intervals of one address space. -/
structure Bill where
  unit : ℕ
  growth : ℕ
  original : ℕ
  extra : ℕ
  finish : ℕ

noncomputable def cost (b : Bill) (v : Variant) (a : Args) (d : View)
    (B : Basis m n) (t : Fin m → ℚ) (s : State) :=
  ListHeaders.price v m n a d s.pc +
  (ListSpine.price (request a d B t s.mem) a.F d.columns a.cache b.unit b.growth
      (s.pc+ListHeaders.ticks v) + b.original + b.finish)

def Rated (b : Bill) (v : Variant) (a : Args) (d : View) (B : Basis m n)
    (t : Fin m → ℚ) (s : State) (P : Program) : Prop :=
  let D := request a d B t s.mem
  ∀ u : State, u.pc = s.pc + ListHeaders.ticks v →
    ∀ h : ListSpine.Entry D a.F d.columns a.cache u,
    ListSpine.Budget D a.F d.columns a.cache b.unit b.growth P u ∧
      ListSpine.RootBudget h P b.growth b.original b.extra

structure ListReturn (v : Variant) (F limit : ℕ) (s : State) (xs : Rows n) (z : State) : Prop where
  pc : z.pc = s.pc+(warm v s.pc).length
  live : z.halted = false
  prior : Kept F s.mem z.mem
  count : z.mem 41 = (xs.length:ℤ)
  data : ∃ R G : ℕ, z.mem 218 = (R:ℤ) ∧ z.mem 248 = (G:ℤ) ∧
    F+14 ≤ R ∧ 265 ≤ R ∧ R + xs.length*n ≤ G ∧ G ≤ limit ∧
    Edge.TableAt z.mem R xs.get ∧ Guest.Clean G z.mem
  read : TrimRAM.readRows n z.mem = xs

structure DirectReturn (F limit w : ℕ) (s : State) (row : Coeff n) (z : State) : Prop where
  pc : z.pc = s.pc+(direct s.pc).length
  live : z.halted = false
  prior : Kept F s.mem z.mem
  data : ∃ R G : ℕ, z.mem 217 = (R:ℤ) ∧ z.mem 225 = (G:ℤ) ∧
    F+14 ≤ R ∧ 265 ≤ R ∧ R+n = G ∧ G ≤ limit ∧
    Edge.RowAt z.mem R row ∧ Edge.Fits w row ∧ Guest.Clean G z.mem

variable {b : Bill} {limit w : ℕ}

theorem hot (h : Start v a d B t₀ t s) (rated : Rated b v a d B t s P)
    (endFee : ListSpine.HotFee (request a d B t s.mem) a.F b.extra limit b.finish
      (s.pc+ListHeaders.ticks v)) (site : Guest.Placed P s.pc (warm v s.pc)) :
    ∃ μ, Stage P s (cost b v a d B t s) (ListSpine.issued (request a d B t s.mem))
      (ListReturn v a.F limit s) μ := by
  unfold warm at site
  obtain ⟨u,pre,pc,fr,entry⟩ := load h (Compile.placed_left site)
  obtain ⟨fee,orig⟩ := rated u pc entry
  have tail := Compile.placed_right site
  rw [ListHeaders.length,← pc] at tail
  rw [← pc] at endFee
  obtain ⟨ν,run,_⟩ := ListSpine.hot_call positioned entry fee orig endFee tail
  rw [pc] at run
  obtain ⟨μ,paid⟩ := run.before pre
  refine ⟨μ,paid.segment,paid.law,?_⟩
  intro e he
  obtain ⟨out,time⟩ := paid.post e he
  exact ⟨⟨by rw [out.pc,pc,warm_length,Nat.add_assoc],out.live,fr.seq out.prior le_rfl,
    out.count,out.data,out.read⟩,time⟩

set_option maxRecDepth 4096 in
theorem cold (h : Start .direct a d B t t s) (rated : Rated b .direct a d B t s P)
    (endFee : ListSpine.ColdFee (request a d B t s.mem) a.F b.extra limit b.finish w
      (s.pc+19)) (site : Guest.Placed P s.pc (direct s.pc)) :
    ∃ μ, Stage P s (cost b .direct a d B t s)
      ((ListSpine.issued (request a d B t s.mem)).map (CleanList.choose B t))
      (DirectReturn a.F limit w s) μ := by
  unfold direct at site
  obtain ⟨u,pre,pc,fr,entry⟩ := load h (Compile.placed_left site)
  obtain ⟨fee,orig⟩ := rated u pc entry
  have tail := Compile.placed_right site
  change u.pc = s.pc+19 at pc
  rw [ListHeaders.length,show ListHeaders.ticks .direct = 19 from rfl,← pc] at tail
  rw [← pc] at endFee
  obtain ⟨ν,run,_⟩ := ListSpine.cold_call positioned entry fee orig endFee tail
  rw [pc] at run
  obtain ⟨μ,paid⟩ := run.before pre
  refine ⟨μ,paid.segment,paid.law,?_⟩
  intro e he
  obtain ⟨out,time⟩ := paid.post e he
  exact ⟨⟨by rw [out.pc,pc,direct_length],out.live,fr.seq out.prior le_rfl,out.data⟩,time⟩

#print axioms positioned
#print axioms direct
#print axioms warm
#print axioms direct_length
#print axioms warm_length
#print axioms hot
#print axioms cold
end CVPRelease.ListInvoke
