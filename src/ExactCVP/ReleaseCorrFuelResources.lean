import ExactCVP.ReleaseCorrFuelPlaced

/-! # Transient words and sparse space on the charged execution -/

namespace CVPRelease.CorrFuel

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add Instr)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

open LinftySVP.Algorithm (space run_one)
open DenomRAM (addrLen)
open GridRAM (WriteBound)

variable {m n p d x y k j : ℕ} {A : Basis m n} {q : ℚ}
  {P : Program} {v z u : State}

theorem reads_fit (p : ℕ) (A : Basis m n) :
    ∀ e ∈ reads p A, GridRAM.transferFits (1+m*n*Grid.entryBits A) e := by
  intro e mem
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  have lt : i < m*n := List.mem_range.mp (List.mem_reverse.mp hi)
  rw [dite_eq_left lt]
  exact (DenomRAM.pair_bits (pairs A) ⟨i,lt⟩).2.trans
    ((DenomRAM.payload_le (fits A)).trans (by unfold DenomRAM.workBits; omega))

theorem writes_card : writes.card = 32 := by decide +kernel

def tempBudget (m n w e b r : ℕ) :=
  2 * (width m n w e b + (r+3*(m*n)+3) + 2) + 1

/-- Only 32 fixed low registers are in the write allowance. Each address
fits in nine bits, independent of the data and code bases. -/
def spaceBudget (m n w e b r : ℕ) :=
  32 * (9 + tempBudget m n w e b r + 1)

namespace Placed

variable (h : Placed A p d x y q P v z k)
include h

theorem temps (src : 257 < p) (live : v.halted = false) (here : At P v.pc (code v.pc)) :
    WriteBound P v k (tempBudget m n (inputLength A) d.size (x.size+y.size) (addrLen p)) := by
  let W := window m n (Grid.entryBits A) p d.size (x.size+y.size)
  obtain ⟨log,len,follow,order⟩ := h.transfers
  have path : Steps W text v.mem z.mem log.length := len.symm ▸ h.paid.path
  have small : ∀ e ∈ log.filterMap id, GridRAM.transferFits (W.env (lowered text).size).width e := by
    rw [order]
    have wide : 1+m*n*Grid.entryBits A ≤ (W.env (lowered text).size).width := by
      simp only [W,window,DenomRAM.window,Window.env,width]
      omega
    intro e he
    have fit := reads_fit p A e he
    cases e <;> exact Nat.le_trans fit wide
  have bound := regular.write_bound path live here follow small
  rw [len] at bound
  have size : (W.env (lowered text).size).width ≤
      width m n (inputLength A) d.size (x.size+y.size) + (addrLen p+3*(m*n)+3) + 2 := by
    have low : 102 ≤ p+2+3*(m*n) := by omega
    have addr : addressBits (p+2+3*(m*n)) ≤ addrLen p+3*(m*n)+3 := by
      rw [← DenomRAM.addrLen_eq, Nat.add_assoc p]
      have := GridRAM.addr_plus p (2+3*(m*n))
      omega
    have fit : Grid.entryBits A ≤ inputLength A := GridRAM.intrinsic A
    simp only [W, window, DenomRAM.window, Window.env, text_size, max_eq_left low, width]
    gcongr
  intro i hi a ha op fetch c hit b hb
  exact (bound i hi a ha op fetch c hit b hb).trans (by unfold tempBudget; omega)

theorem sparse (src : 257 < p) (live : v.halted = false) (here : At P v.pc (code v.pc))
    (le : j ≤ k) (hu : u ∈ (run P j v).support) :
    let S := spaceBudget m n (inputLength A) d.size (x.size+y.size) (addrLen p)
    space u.mem ≤ space v.mem + S ∧ u.peak ≤ max v.peak (space v.mem + S) := by
  intro S
  have tmp := h.temps src live here
  have small {l : ℕ} {w : State} (hl : l ≤ k) (hw : w ∈ (run P l v).support) :
      space w.mem ≤ space v.mem + S := by
    have cap : ∀ r ∈ writes, r ≤ 256 := by intro r hr; rw [mem_writes] at hr; omega
    have sp := DenomRAM.space_frame (h.paid.written.frame l hl w hw) cap (tmp.changed hl hw)
    rw [writes_card] at sp
    exact sp
  refine ⟨small le hu,?_⟩
  induction j generalizing u with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hu
    exact le_max_left ..
  | succ j ih =>
    have sp := small le hu
    rw [run_add] at hu
    obtain ⟨w,hw,hu⟩ := (PMF.mem_support_bind_iff _ _ _).mp hu
    rw [run_one] at hu
    exact (DenomRAM.step_peak hu).trans
      (max_le (ih (Nat.le_of_succ_le le) hw) (sp.trans (le_max_right ..)))

end Placed

#print axioms spaceBudget
#print axioms reads_fit
#print axioms Placed.temps
#print axioms Placed.sparse

end CVPRelease.CorrFuel
