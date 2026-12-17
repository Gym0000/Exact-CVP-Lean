import ExactCVP.ReleaseRootPassControl

/-! The parent installs the Burst ABI at the current output cursor. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.RootPass

open Chronology
open Slots (Exact)
open Middle (Bases byHome slot)

variable {w : Window} {u B b k j n : ℕ} {p : Bases} {m v : Memory}
    {a : Layout u} {side : Fin u → Bool} {f : Fin u → ℕ}
    {i l x y : Fin u} {d e : Bool} {hs : List (Hit u)}

def hit (a : Layout u) (side : Fin u → Bool) (i : Fin u) (b : ℕ) :=
  (rootStep a side (bank a side i.val) i b).2

theorem hit_spec (a : Layout u) (side : Fin u → Bool) (i : Fin u) (b : ℕ) :
    (hit a side i b).reads = (hit a side i b).out.length ∧
    (hit a side i b).reads ≤ b := Rows.arrive_visits ..

theorem hit_size (a : Layout u) (side : Fin u → Bool) (i : Fin u) (b : ℕ) :
    (hit a side i b).reads = min b (row a side i).size := by
  simp only [hit, rootStep, Burst.arrive_eq, Burst.visit_eq, row]

theorem layout (sp : Space w p u B) (r : Ranks a f) (bal : n + b = B)
    (side : Fin u → Bool) (i : Fin u) :
    Burst.Layout w (partner p a side i) (row a side i).size (p.out+3*n) b := by
  have high := sp.tmpHigh
  have low := sp.outHigh
  have top := sp.tmpEnd
  have endOut := sp.outEnd
  have sep := sp.regions
  have size := r.length side i.val i (!(side i))
  obtain ⟨lo,hi⟩ := base_bounds p (a.addr i) (!(side i))
  unfold partner
  rw [row_size]
  refine ⟨by omega, by omega, by omega, by omega, apart_disjoint ?_⟩
  unfold apart at sep ⊢
  omega

theorem burst_sub (p : Bases) (u n j : ℕ) :
    Burst.footprint (p.out+3*n) j ⊆ writes p u (n+j) := by
  intro q h
  have hq := Burst.footprint_sub h
  rw [Burst.mem_writes, Burst.mem_regs] at hq
  rw [mem_writes, mem_regs]
  omega

theorem update_after (sp : Space w p u B) (r : Ranks a f)
    (st : Core p a side B i.val b hs m) (ptr : m 26 = (own p a side i : ℤ))
    (fr : SameOutside (Burst.footprint (p.out+3*hs.length) (hit a side i b).reads) m v)
    (ret : Burst.Return b (p.out+3*hs.length) (hit a side i b).reads v)
    (data : WordsAt v (p.out+3*hs.length) (Burst.encode (hit a side i b).out)) :
    Core p a side B i.val (b-(hit a side i b).reads) (hs ++ (hit a side i b).out) v ∧
    v 26 = (own p a side i : ℤ) := by
  have bal := st.balance
  have ⟨len,le⟩ := hit_spec a side i b
  have high := sp.outHigh
  have low := sp.tmpHigh
  have sep := sp.regions
  unfold apart at sep
  have frame := fr.mono Burst.footprint_sub
  have reg (q : ℕ) (range : (26 ≤ q ∧ q ≤ 32) ∨ q = 202) : v q = m q :=
    frame _ (by rw [Burst.mem_writes, Burst.mem_regs]; omega)
  have save := st.data.keep sp (fr.mono ((burst_sub p u _ _).trans (writes_mono (by omega))))
  have old : WordsAt v p.out (Burst.encode hs) := by
    apply Burst.keep_words high _ st.out frame
    rw [Burst.encode_length]
    exact apart_disjoint (Or.inl le_rfl)
  refine ⟨⟨save, (reg _ (by decide)).trans st.rows, (reg _ (by decide)).trans st.stride,
    (reg _ (by decide)).trans st.unit, (reg _ (by decide)).trans st.idx, ret.quota, ?_, ?_, ?_,
    Burst.append_output old data⟩, (reg _ (by decide)).trans ptr⟩
  · rw [ret.ptr, List.length_append, len, Nat.mul_add, Nat.add_assoc]
  · rw [List.length_append]
    omega
  · exact st.cells.keep r (fun q lo hi => frame q (by
      rw [Burst.mem_writes, Burst.mem_regs]
      omega))

theorem call_exact (sp : Space w p u B) (r : Ranks a f)
    (st : Core p a side B i.val b hs m) (ptr : m 26 = (own p a side i : ℤ))
    (args : Burst.Fixed (partner p a side i) (row a side i).size i (side i) m) :
    let h := hit a side i b
    Exact w Burst.burst m (Burst.ticks h.reads) (writes p u (hs ++ h.out).length)
      (fun v => Core p a side B i.val (b-h.reads) (hs ++ h.out) v ∧
        v 26 = (own p a side i : ℤ)) := by
  intro h
  have input : Burst.Input (partner p a side i) (row a side i) i (side i)
      b (p.out+3*hs.length) m := ⟨⟨args,st.quota,st.ptr⟩,st.cells.row i⟩
  have run := Burst.burst_exact (layout sp r st.balance side i) input (Burst.fits_of_high sp.count)
  rw [← hit_size] at run
  refine run.mono ?_ ?_
  · rw [List.length_append, ← (hit_spec a side i b).1]
    exact burst_sub ..
  · intro v fr res
    obtain ⟨ret,out⟩ := Burst.Result.arrive (r := bank a side i.val (a.addr i)) res
    exact update_after sp r st ptr fr ret out

end CVPRelease.RootPass
