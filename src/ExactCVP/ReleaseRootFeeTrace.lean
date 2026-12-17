import ExactCVP.ReleaseRootFeePath

/-! # Prefix and clock contracts for the full placed fragments -/
namespace CVPRelease.RootFee

open LinftySVP.Algorithm (Program State run bits)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.RAM.Lib (PrefixIn)
open RSA.RAM.Lib.Compose (Runs writePrefix_append writePrefix_mono)
open Spec (Coeff)
open RootReturn (Data Back)
open CVP.Parameters (Schedule Cost)

variable {s u l e z : State} {P : Program} {m n k H B F L : ℕ}
    {D : Data m n} {raw : List (Coeff n)} {c : Schedule} {X : Cost} {j : Mode}

def image : Mode → ℕ → Program
  | .cold => RootReturn.cold
  | .hot => RootReturn.hot

def cursor : Mode → ℕ
  | .cold => 225
  | .hot => 248

noncomputable def footprint (j : Mode) (D : Data m n) (B F : ℕ) (raw : List (Coeff n)) (pc : ℕ) :=
  let E := listWrites (call D B F raw pc)
  match j with
  | .cold => E ∪ DirectPick.suffixWrites (D.site B F raw) (D.out raw).length n
  | .hot => E

noncomputable def ticks (j : Mode) (D : Data m n) (raw : List (Coeff n)) (k : ℕ) :=
  match j with
  | .cold => 46+k + (5+DirectPick.ticks (D.out raw).length m n)
  | .hot => 46+k

/-- All intermediate states remain accessible through the original contracts.
Here k counts precisely the steps of ListFuel. -/
def Path (j : Mode) (D : Data m n) (H B F : ℕ) (raw : List (Coeff n))
    (P : Program) (s z : State) (k : ℕ) : Prop :=
  match j with
  | .cold => ∃ u l e, PickPath D H B F raw P s u l e z k
  | .hot => ∃ u, ListPath D H B F raw P s u z k

theorem path (back : Back D H B F raw s) (pl : Guest.Placed P s.pc (image j s.pc)) :
    ∃ z k, Path j D H B F raw P s z k := by
  cases j
  · obtain ⟨u,l,e,z,k,r⟩ := pick_path back pl
    exact ⟨z,k,u,l,e,r⟩
  · obtain ⟨u,z,k,r⟩ := list_path back pl
    exact ⟨z,k,u,r⟩

theorem PickPath.trace (p : PickPath D H B F raw P s u l e z k) :
    let site := D.site B F raw
    let out := D.out raw
    let E := DirectPick.suffixWrites site out.length n
    let b := 5 + DirectPick.ticks out.length m n
    run P (46+k+5) s = PMF.pure e ∧
    run P (46+k+b) s = PMF.pure z ∧
    WritePrefix P s (46+k+b) (footprint .cold D B F raw s.pc) ∧
    Runs (DirectPick.window site out.length m n (D.digits B F raw)) DirectPick.suffix
      l.mem b E (fun v => v = z.mem ∧ DirectPick.Result site D.A D.t out v) ∧
    PrefixIn DirectPick.suffix l.mem b E ∧ SameOutside E l.mem z.mem := by
  intro site out E b
  have move : DirectPick.Refresh site m n P l e :=
    (p.cold.chain.between.resolve_left (by rintro ⟨h,_⟩; contradiction)).2
  obtain ⟨law,_,lib,pre,fr⟩ := p.cold.suffix
  have tail : WritePrefix P l b E := writePrefix_append move.run_eq
    (writePrefix_mono move.prefix_writes Finset.subset_union_left)
    (writePrefix_mono p.cold.chain.pick.paid.writes Finset.subset_union_right)
  exact ⟨(CVPRelease.Input.continue_run p.list.law _).trans move.run_eq,
    (CVPRelease.Input.continue_run p.list.law _).trans law,
    writePrefix_append p.list.law (writePrefix_mono p.list.writes Finset.subset_union_left)
      (writePrefix_mono tail Finset.subset_union_right),lib,pre,fr⟩

theorem ListPath.zone (p : ListPath D H B F raw P s u l k)
    {i : ℕ} (hi : 256 < i) (hit : i ∈ listWrites (call D B F raw s.pc)) :
    F ≤ i ∧ i < (D.site B F raw).free := by
  rcases Finset.mem_union.mp hit with load | later
  · rw [RootReturn.mem_load] at load
    omega
  · obtain ⟨_,_,_,_,q,_⟩ := p.placed.stages
    exact q.zone hi later

namespace Path

variable (p : Path j D H B F raw P s z k)
include p

theorem zone {i : ℕ} (hi : 256 < i) (hit : i ∈ footprint j D B F raw s.pc) :
    F ≤ i ∧ i < next j D B F raw := by
  cases j
  · obtain ⟨u,l,e,r⟩ := p
    have le := increments D B F raw
    rcases Finset.mem_union.mp hit with first | second
    · obtain ⟨lo,lt⟩ := r.list.zone hi first
      exact ⟨lo,lt.trans_le le.2.1⟩
    rcases Finset.mem_union.mp second with move | pick
    · rw [DirectPick.mem_refresh] at move
      omega
    rcases DirectPick.mem_writes.mp pick with low | ⟨lo,lt⟩
    · have := DirectPick.low_range low
      omega
    exact ⟨le.1.trans ((Nat.le_add_right ..).trans lo),lt⟩
  · obtain ⟨u,r⟩ := p
    exact r.zone hi hit

theorem physical :
    run P (ticks j D raw k) s = PMF.pure z ∧
    WritePrefix P s (ticks j D raw k) (footprint j D B F raw s.pc) ∧
    FlagImage.Local P s z (cost j D H B F raw s.pc) ∧
    z.pc = s.pc + (image j s.pc).length ∧
    z.mem (cursor j) = (next j D B F raw : ℤ) ∧ Guest.Clean (next j D B F raw) z.mem := by
  cases j
  · obtain ⟨u,l,e,r⟩ := p
    have pick := r.cold.chain.pick.result
    have clean := pick.clean
    rw [pick.endpoints.2.2] at clean
    exact ⟨r.trace.2.1,r.trace.2.2.1,r.cold.paid,by rw [image,RootReturn.cold_length,r.cold.pc],
      pick.next,clean⟩
  · obtain ⟨u,r⟩ := p
    exact ⟨r.law,r.writes,r.hot.paid,by rw [image,RootReturn.hot_length,r.hot.pc],
      r.hot.result.free,r.hot.result.tail⟩

theorem prefixes {i : ℕ} {a : State} (le : i ≤ ticks j D raw k) (mem : a ∈ (run P i s).support) :
    a.halted = false ∧ a.time ≤ z.time ∧
    SameOutside (footprint j D B F raw s.pc) s.mem a.mem ∧
    (∀ v, 256 < v → (v < F ∨ next j D B F raw ≤ v) → a.mem v = s.mem v) := by
  obtain ⟨law,writes,paid,_⟩ := p.physical
  obtain ⟨y,hy,later⟩ := LinftySVP.Algorithm.run_support_extend P s a le mem
  rw [law,PMF.mem_support_pure_iff] at hy
  subst y
  have frame := writes.frame i le a mem
  refine ⟨GridRAM.live_prefix law paid.live le mem,(FasterSVP.RAM.run_mono P _ a z later).1,frame,?_⟩
  intro v hi out
  exact frame _ fun hit => by have := p.zone hi hit; omega

end Path

/-- A detailed execution with the price, elapsed time and cursor
certified on its very own final state. -/
structure Return (j : Mode) (c : Schedule) (X : Cost) (L : ℕ)
    (D : Data m n) (H B F : ℕ) (raw : List (Coeff n)) (P : Program) (s z : State) (k : ℕ) : Prop where
  path : Path j D H B F raw P s z k
  bounds : Estimate j c X L D H B F raw s.pc
  law : run P (ticks j D raw k) s = PMF.pure z
  live : z.halted = false
  fuel : ticks j D raw k ≤ z.time - s.time
  elapsed : z.time - s.time ≤ cost j D H B F raw s.pc
  frame : SameOutside (footprint j D B F raw s.pc) s.mem z.mem
  position : (z.mem (cursor j)).toNat = next j D B F raw
  clean : Guest.Clean (z.mem (cursor j)).toNat z.mem

theorem execute (h : Input j c X L D raw) (back : Back D H B F raw s)
    (pc : s.pc.size ≤ X n L) (free : F.size ≤ X n L)
    (pl : Guest.Placed P s.pc (image j s.pc)) :
    ∃ z k, Return j c X L D H B F raw P s z k := by
  obtain ⟨z,k,p⟩ := path back pl
  obtain ⟨law,writes,pay,_,out,clean⟩ := p.physical
  have mem : z ∈ (run P (ticks j D raw k) s).support := by rw [law]; simp
  have low := PublicCopy.live_ticks mem pay.live
  have high := pay.time
  have eq := congrArg Int.toNat out
  rw [Int.toNat_natCast] at eq
  exact ⟨z,k,p,h.estimate (ports_of_back back free pc),law,pay.live,
    by omega,by omega,writes.frame _ le_rfl _ mem,eq,eq.symm ▸ clean⟩

#print axioms image
#print axioms cursor
#print axioms PickPath.trace
#print axioms Path.physical
#print axioms Path.prefixes
#print axioms execute

end CVPRelease.RootFee
