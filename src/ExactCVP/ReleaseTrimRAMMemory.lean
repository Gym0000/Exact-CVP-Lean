import ExactCVP.ReleaseTrimRAMCost

/-! Memory-only entry and the specialization to ScoreRAM's cleared keys. -/
namespace CVPRelease.TrimRAM
open LinftySVP.Algorithm.Structured (SameOutside Op)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun)
open Split (IntTable)
open LinftySVP.Algorithm (Memory bits addressBits Program State run bits_add_bound bits_mul_bound bits_sub_bound)

open LinftySVP.Algorithm.Structured (At)
open Edge (tableView rowView)
open Spec (Basis Coeff)
open CVPBase.Distance (denominator squared key)
variable {W : Window} {s y : Memory} {c : Params} {u w k : ℕ} {f : Fin u → ℤ}
variable {src dst n : ℕ} {Z : IntTable u n} {is : List (Fin u)}

variable {P : Program} {a : State}

/-- Only the read-only descriptor is constrained. In particular 20, 22,
41, 220 and every word of both destinations may initially be arbitrary. -/
structure Args (c : Params) (src dst u n : ℕ) (s : Memory) : Prop where
  a : s 200 = (c.a : ℤ)
  d : s 201 = (c.d : ℤ)
  e : s 202 = c.e
  b : s 203 = c.b
  q : s 204 = c.q
  stride : s 211 = (n : ℤ)
  src : s 214 = (src : ℤ)
  count : s 215 = (u : ℤ)
  scores : s 216 = (c.scores : ℤ)
  ids : s 217 = (c.ids : ℤ)
  dst : s 218 = (dst : ℤ)

noncomputable def dataWidth (c : Params) (src u n : ℕ) (s : Memory) :=
  max (max (bits c.e) (max (bits c.b) (bits c.q)))
    (max (Finset.univ.sup fun i : Fin u => bits (s (c.scores+i.val)))
      (Finset.univ.sup fun j : Fin (u*n) => bits (s (src+j.val))))

theorem data_fits (c : Params) (src u n : ℕ) (s : Memory) :
    Bounds c (rowView s c.scores u) (dataWidth c src u n s) ∧
    FitsTable (dataWidth c src u n s) (tableView s src u n) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    exact le_trans (Finset.le_sup (f := fun j : Fin u => bits (s (c.scores+j.val)))
      (Finset.mem_univ i)) ((le_max_left ..).trans (le_max_right ..))
  · exact (le_max_left ..).trans (le_max_left ..)
  · exact ((le_max_left ..).trans (le_max_right ..)).trans (le_max_left ..)
  · exact ((le_max_right ..).trans (le_max_right ..)).trans (le_max_left ..)
  · apply Edge.RegionFits.rows
    intro j hj
    exact le_trans (Finset.le_sup (f := fun i : Fin (u*n) => bits (s (src+i.val)))
      (Finset.mem_univ ⟨j,hj⟩)) ((le_max_right ..).trans (le_max_right ..))

/-- The width is a proof-side measurement of exactly the input data. -/
theorem from_memory (l : Separated c src dst u n) (h : Args c src dst u n a.mem)
    (live : a.halted = false) (code : At P a.pc (trimProgram a.pc)) :
    ∃ b, Returned c src dst n (dataWidth c src u n a.mem) (rowView a.mem c.scores u) P a b ∧
      Output c src dst (rowView a.mem c.scores u) (tableView a.mem src u n) b.mem := by
  obtain ⟨fit, vals⟩ := data_fits c src u n a.mem
  exact placed l ⟨⟨h.count, h.scores, fun _ => rfl⟩, h.a, h.d, h.e, h.b, h.q, h.ids⟩
    fit ⟨h.stride, h.src, h.dst, fun _ _ => rfl⟩ vals live code

variable {p : ℕ} {A : Basis p n} {t : Fin p → ℚ} {margin : ℚ} {xs : List (Coeff n)}

theorem represents_keys (e : c.e = (denominator A t : ℤ)) (q : 0 < c.q)
    (m : margin = (c.b : ℚ) / c.q) :
    Represents c A t margin xs (ScoreRAM.scores (ScoreRAM.clearedX A t)
      (ScoreRAM.clearedV A t) xs.get) := by
  refine ⟨by rw [e]; exact_mod_cast CVPBase.Distance.denominator_pos A t, q, m, ?_⟩
  intro i
  change (key A t (xs.get i) : ℚ) = _
  rw [CVPBase.Distance.key_eq, e, Int.cast_natCast]

/-- The semantic interface can also measure widths and read scores directly
from memory. Only their actual scaling and the resident payloads are premises. -/
theorem checked_from_memory (l : Separated c src dst xs.length n)
    (h : Args c src dst xs.length n a.mem) (rows : TableAt a.mem src xs.get)
    (rep : Represents c A t margin xs (rowView a.mem c.scores xs.length))
    (live : a.halted = false) (code : At P a.pc (trimProgram a.pc)) :
    ∃ b, Returned c src dst n (dataWidth c src xs.length n a.mem)
        (rowView a.mem c.scores xs.length) P a b ∧
      Result c src dst A t margin xs (rowView a.mem c.scores xs.length) b.mem := by
  obtain ⟨fit, vals⟩ := data_fits c src xs.length n a.mem
  have eq : tableView a.mem src xs.length n = xs.get := funext fun i => funext (rows i)
  rw [eq] at vals
  exact trim_placed l ⟨⟨h.count, h.scores, fun _ => rfl⟩, h.a, h.d, h.e, h.b, h.q, h.ids⟩
    fit ⟨h.stride, h.src, h.dst, rows⟩ vals rep live code

#print axioms from_memory
#print axioms checked_from_memory
end CVPRelease.TrimRAM
