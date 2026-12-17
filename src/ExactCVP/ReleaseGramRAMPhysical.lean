import ExactCVP.ReleaseGramRAMSafe

/-!
# Physical interfaces with address and width budgets chosen from the input

The limit for the price is exactly the return PC. Neither interface
requires bounds on the contents or addresses of unrelated live cells.
-/

namespace CVPRelease.GramRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Column dot blend project)
open Edge (ExactRun Fits RowAt)
open LinftySVP.Algorithm renaming bits → ramBits, addressBits → addrBits, Memory → Mem,
  Program → Prog, State → RamState, run → ramRun
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

open Edge (rowView RegionFits)

def dotWindow (p q m w : ℕ) : Window := ⟨258, max (p+m) (q+m), 2*w, by decide⟩

def projectWindow (p q r m w : ℕ) : Window :=
  ⟨258, max (max (p+m) (q+m)) (r+m), 3*w, by decide⟩

/-- Per-instruction upper bound using the larger of the exclusive memory
endpoint and the return address. -/
def charge (hi pc width : ℕ) :=
  let b := addrBits (max hi pc)
  1 + 3*b + (width + b + 3)^2

variable {P : Prog} {z : RamState} {p q r m w : ℕ}

theorem dot_from_memory_placed (hp : 257 < p) (hq : 257 < q)
    (dim : z.mem 210 = (m : ℤ)) (pivot : z.mem 211 = (p : ℤ)) (original : z.mem 212 = (q : ℤ))
    (hv : RegionFits z.mem p m w) (hx : RegionFits z.mem q m w)
    (live : z.halted = false) (here : At P z.pc (dotProgram z.pc)) :
    ∃ u, ramRun P (10*m+6) z = PMF.pure u ∧ u.pc = z.pc+15 ∧ u.halted = false ∧
      u.mem 220 = dot (rowView z.mem p m) (rowView z.mem q m) ∧
      ramBits (u.mem 220) ≤ 2*w + m.size ∧
      u.time ≤ z.time + charge (max (p+m) (q+m)) (z.pc+15) (2*w) * (10*m+6) ∧
      WritePrefix P z (10*m+6) dotWrites ∧
      ∀ i ≤ 10*m+6, ∀ a ∈ (ramRun P i z).support, SameOutside dotWrites z.mem a.mem := by
  have lay : DotLayout (dotWindow p q m w) p q m :=
    ⟨hp,hq,le_max_left ..,le_max_right ..⟩
  have entry : DotInput p q (rowView z.mem p m) (rowView z.mem q m) z.mem :=
    ⟨dim,pivot,original,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨u, h⟩ := dot_placed lay entry (w := w)
    (fun i => hv _ i.isLt) (fun i => hx _ i.isLt) le_rfl live here
  rw [← (tick_counts m).1]
  exact ⟨u, h.run_eq, h.pc, h.live, h.result.value, h.result.bound,
    h.log_cost le_rfl, h.targets, fun _ hi _ ha => h.frame_at hi ha⟩

/-- The full two-pass contract in terms of entry memory and the actual
host execution. Rows may abut and the two inputs may coincide. -/
theorem project_from_memory_placed (hp : 257 < p) (hq : 257 < q) (hr : 257 < r)
    (vp : Disjoint (rg p m) (rg r m)) (xp : Disjoint (rg q m) (rg r m))
    (dim : z.mem 210 = (m : ℤ)) (pivot : z.mem 211 = (p : ℤ)) (original : z.mem 212 = (q : ℤ))
    (residual : z.mem 213 = (r : ℤ)) (pos : 0 < z.mem 214)
    (hd : ramBits (z.mem 214) ≤ w) (he : ramBits (z.mem 215) ≤ w)
    (hv : RegionFits z.mem p m w) (hx : RegionFits z.mem q m w) (hy : RegionFits z.mem r m w)
    (live : z.halted = false) (here : At P z.pc (projectProgram z.pc)) :
    let v := rowView z.mem p m
    let x := rowView z.mem q m
    let y := rowView z.mem r m
    ∃ u, ramRun P (23*m+11) z = PMF.pure u ∧ u.pc = z.pc+32 ∧ u.halted = false ∧
      u.mem 220 = dot v x ∧ RowAt u.mem r (project (z.mem 214) (z.mem 215) v x y) ∧
      ramBits (u.mem 220) ≤ 2*w + m.size ∧
      (∀ i : Fin m, ramBits (u.mem (r+i.val)) ≤ 3*w + m.size + 1) ∧
      u.time ≤ z.time + charge (max (max (p+m) (q+m)) (r+m)) (z.pc+32) (3*w) * (23*m+11) ∧
      WritePrefix P z (23*m+11) (projectWrites r m) ∧
      ∀ i ≤ 23*m+11, ∀ a ∈ (ramRun P i z).support, a.halted = false ∧
        SameOutside (projectWrites r m) z.mem a.mem ∧ Kept z.mem a.mem ∧
        RowAt a.mem p v ∧ RowAt a.mem q x := by
  intro v x y
  have lay : Layout (projectWindow p q r m w) p q r m :=
    ⟨⟨hp,hq,(le_max_left ..).trans (le_max_left ..),(le_max_right ..).trans (le_max_left ..)⟩,
      hr,le_max_right ..,vp,xp⟩
  have entry : Input p q r (z.mem 214) (z.mem 215) v x y z.mem :=
    ⟨⟨dim,pivot,original,fun _ => rfl,fun _ => rfl⟩,residual,rfl,rfl,fun _ => rfl⟩
  obtain ⟨u, h, pc, _, pre⟩ := project_placed lay entry pos hd he (fun i => hv _ i.isLt)
    (fun i => hx _ i.isLt) (fun i => hy _ i.isLt) le_rfl live here
  rw [← (tick_counts m).2.2.1]
  refine ⟨u, h.run_eq, pc, h.live, h.result.value, h.result.output.ys, h.result.bound,
    ?_, h.log_cost le_rfl, h.targets, fun i hi a ha => ⟨h.live_at hi ha, pre i hi a ha⟩⟩
  intro i
  have bound := h.result.words i
  unfold projectWidth dotWidth at bound
  omega

#print axioms dot_from_memory_placed
#print axioms project_from_memory_placed

end CVPRelease.GramRAM
