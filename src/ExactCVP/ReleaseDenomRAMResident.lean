import ExactCVP.ReleaseDenomRAMCopy

/-! # Calling the denominator fragment directly from the loader's memory -/

namespace CVPRelease.DenomRAM.Stage

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.RAM.Lib.Build (Trace)
open Edge (ExactRun)
open Spec (Basis cvpBits)

variable {W : Window} {m u : Memory} {l r n k : ℕ} {f : Fin (2*l) → ℤ}

variable {B : Basis r n} {t : Fin r → ℚ}

theorem args_exact (room : limit l ≤ W.hi) (h : Registers m l 0) :
    ∃ u, ExactRun W (block argOps) m u 4 {210,211,212} ∧ Args (source l) (dest l) l u := by
  have cap := (layout room).room
  unfold limit dest at room
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wl : bits (m 21) ≤ (W.env 0).width := by rw [h.length]; exact address_word (by omega)
  have ws : bits (m 24) ≤ (W.env 0).width := by rw [h.high]; exact address_word (by omega)
  have sum : bits (m 24 + m 21) ≤ (W.env 0).width := by
    rw [h.high, h.length, ← Nat.cast_add]
    exact address_word (by omega)
  have safe : safeBlock W argOps m := by
    simp [argOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      operands, memoryAddresses, Finsupp.update_apply, h.one, one, wl, ws]
    omega
  have wr : writesIn {210,211,212} argOps m := by
    simp [argOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock argOps safe wr, ?_⟩
  constructor <;> simp [argOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    h.one, h.length, h.high, dest, two_mul, add_assoc]

theorem move_exact (room : limit (r*n+r) ≤ W.hi)
    (height : m 30 = (r : ℤ)) (rank : m 31 = (n : ℤ)) (wn : n.size ≤ W.width)
    (wide : ∀ i : Fin (2*(r*n+r)), bits (m (32+i.val)) ≤ (W.env 0).width) :
    let l := r*n+r
    ∃ u, ExactRun W staging m u (moveTicks l) (touched l) ∧ Args (source l) (dest l) l u ∧
      ∀ i : Fin (2*l), u (source l+i.val) = m (32+i.val) := by
  intro l
  let g : Fin (2*l) → ℤ := fun i => m (32+i.val)
  have entry : Source m g := ⟨fun _ => rfl⟩
  obtain ⟨a, start, first⟩ := start_exact room entry wide height rank wn
  obtain ⟨b, loop, done⟩ := copy_loop room wide first
  obtain ⟨u, last, args⟩ := args_exact room done.regs
  have pre : work ⊆ touched l :=
    Finset.Subset.trans (show work ⊆ area l from Finset.subset_union_left) Finset.subset_union_left
  refine ⟨u, (start.enlarge pre).seq ((loop.enlarge Finset.subset_union_left).seq
    (last.enlarge Finset.subset_union_right)), args, fun i => ?_⟩
  exact (last.frame _ (by simp only [Finset.mem_insert, Finset.mem_singleton, source]; omega)).trans
    (done.copied i (Nat.zero_le _))

/-- The only input to the caller is the public parser's result. No high
memory, descriptor or control cell is supplied as an additional premise. -/
theorem resident_exact (res : Input.Resident B t m) (room : limit (r*n+r) ≤ W.hi)
    (width : (cvpBits B t).length ≤ W.width) :
    let l := r*n+r
    ∃ u, ExactRun W staging m u (moveTicks l) (touched l) ∧
      Ready (source l) (dest l) (pairs B t) u := by
  intro l
  have data := resident_tail res
  have wide (i : Fin (2*l)) : bits (m (32+i.val)) ≤ (W.env 0).width := by
    have hi := i.isLt.trans_eq (after_length B t).symm
    rw [wordsAt_get data _ hi]
    have mem : ((Input.fields B t).drop 2)[i.val] ∈ Input.fields B t :=
      List.drop_subset _ _ (List.getElem_mem hi)
    have bound : bits ((Input.fields B t).drop 2)[i.val] ≤ (cvpBits B t).length :=
      Input.field_width mem
    apply (bound.trans width).trans
    simp [Window.env]
    omega
  obtain ⟨u, path, args, moved⟩ := move_exact room res.height res.rank
    ((Wire.cvpBits_dimension_sizes B t).2.trans width) wide
  refine ⟨u, path, parsed_ready args (fun i => ?_)⟩
  exact (moved ⟨i.val, i.isLt.trans_eq (after_length B t)⟩).trans (data i)

/-- The optional adapter and the very same denominator text as the general
kernel. No arithmetic result is assumed at the call site. -/
theorem caller_exact (res : Input.Resident B t m) (room : limit (r*n+r) ≤ W.hi)
    (width : (cvpBits B t).length ≤ W.width) :
    let l := r*n+r
    ∃ u, ExactRun W caller m u (callerTicks l) (allWrites l) ∧
      Written (source l) (dest l) (pairs B t) u ∧ Prepared B t (dest l) u := by
  intro l
  obtain ⟨a, stage, ready⟩ := resident_exact res room width
  obtain ⟨u, call, out⟩ := denom_exact (layout room) ready (wire_env B t width)
  exact ⟨u, (stage.enlarge Finset.subset_union_left).seq (call.enlarge Finset.subset_union_right),
    out, out.prepared⟩

theorem resident_run (res : Input.Resident B t m) :
    let l := r*n+r
    Runs (window (limit l) (cvpBits B t).length) caller m (callerTicks l) (allWrites l)
      (fun u => Written (source l) (dest l) (pairs B t) u ∧ Prepared B t (dest l) u) := by
  intro l
  obtain ⟨_, path, value⟩ := caller_exact (W := window (limit l) (cvpBits B t).length)
    res le_rfl le_rfl
  exact path.runs value

#print axioms move_exact
#print axioms resident_exact
#print axioms caller_exact
#print axioms resident_run

end CVPRelease.DenomRAM.Stage
