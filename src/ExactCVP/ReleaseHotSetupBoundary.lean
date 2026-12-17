import ExactCVP.ReleaseHotSetupDirty
import ExactCVP.ReleaseHotSetupBill

/-! # Executions at the lower address boundary, over dirty buffers, and without rank -/
namespace CVPRelease.HotSetup

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open ActualTags (queries bitLift)
open TapeRAM (Tape image)
open Edge (ExactRun)

namespace Boundary
open WarmClear.Boundary (install line point line_rank line_queries firstWords secondWords
  matrix target tags first second example_queries)

theorem located (pre body rest : Program) : At (pre ++ (body ++ rest)) pre.length body := by
  intro i hi
  rw [List.getElem?_append_right (by omega : pre.length ≤ pre.length+i),
    Nat.add_sub_cancel_left, List.getElem?_append_left hi]

/-- Only the four direct words and the original wire are installed.
The program is responsible for every other initial value it reads. -/
theorem fixture {m n : ℕ} (B : Basis m n) (t : Fin m → ℚ) (old : Memory)
    (F : ℕ) (space : 265 + CVPRelease.Input.fieldCount m n ≤ F) :
    ∃ s, Source 265 F B t s ∧ (∀ i ≥ F, s i = old i) ∧ s 257 = old 257 ∧
      (∀ i, 150 ≤ i → i ≤ 157 → s i = old i) := by
  obtain ⟨a, regs, regFrame⟩ := install (old.update 212 F) 239 [265,n,m]
  obtain ⟨v, data, fr⟩ := install a 265 (CVPRelease.Input.fields B t)
  have keep (i : ℕ) (hi : i < 265 ∨ F ≤ i) : v i = a i :=
    fr _ (by rw [mem_rg, CVPRelease.Input.fields_length]; omega)
  have before (i : ℕ) (hi : i = 257 ∨ 150 ≤ i ∧ i ≤ 157 ∨ F ≤ i) : v i = old i := by
    have lo : 265 ≤ F := (Nat.le_add_right ..).trans space
    rw [keep _ (by omega), regFrame _ (by rw [mem_rg]; change ¬ (239 ≤ i ∧ i < 239+3); omega),
      Finsupp.update_apply, ite_eq_right (by omega)]
  have free : v 212 = (F:ℤ) := by
    rw [keep _ (.inl (by decide)), regFrame _ (by change 212 ∉ rg 239 3; decide), Finsupp.update_apply, ite_eq_left rfl]
  refine ⟨v, ⟨⟨(keep _ (.inl (by decide))).trans (regs 0), (keep _ (.inl (by decide))).trans (regs 1),
    (keep _ (.inl (by decide))).trans (regs 2), free⟩, le_rfl, data, .inl ?_⟩,
    fun i hi => before i (.inr (.inr hi)), before 257 (.inl rfl),
    fun i l r => before i (.inr (.inl ⟨l,r⟩))⟩
  unfold CVPRelease.Input.fieldCount at space
  omega

/-- The two empty headers can coincide with the incoming clean cursor.
The shift has length zero, both unit products and both empty caches are paid. -/
theorem empty (pre rest : Program) (old : Memory) (clean : Guest.Clean 265 old)
    (time peak : ℕ) :
    let P := pre ++ (code pre.length ++ rest)
    ∃ x z : State, ∃ k ≤ 297, x.pc = pre.length ∧ x.time = time ∧ x.peak = peak ∧
      Entry 265 265 (0 : Basis 0 0) 0 x.mem ∧ z ∈ (run P k x).support ∧
      z.pc = pre.length+820 ∧ z.halted = false ∧ z.mem 257 = old 257 ∧
      z.mem 265 = 0 ∧ z.mem 266 = 0 ∧ z.mem 267 = 1 ∧ z.mem 268 = 1 ∧
      z.mem 269 = 1 ∧ z.mem 270 = 1 ∧ z.mem 212 = 271 ∧ Guest.Clean 271 z.mem := by
  intro P
  obtain ⟨s, regs, fr⟩ := install (old.update 212 265) 239 [265,0,0]
  have high (i : ℕ) (hi : 257 ≤ i) : s i = old i := by
    rw [fr _ (by rw [mem_rg]; change ¬ (239 ≤ i ∧ i < 239+3); omega),
      Finsupp.update_apply, ite_eq_right (by omega)]
  have tail : Guest.Clean 265 s := fun i h => (high _ (by omega)).trans (clean i h)
  let x : State := ⟨pre.length, s, false, time, peak⟩
  have entry : Entry 265 265 (0 : Basis 0 0) 0 x.mem := by
    refine ⟨⟨regs 0, regs 1, regs 2, ?_⟩, le_rfl, le_rfl, ?_, tail⟩
    · change s 212 = _
      rw [fr _ (by decide)]; simp
    · change WordsAt s 265 [0,0]
      exact wordsAt_cons.mpr ⟨tail 265 le_rfl, wordsAt_cons.mpr
        ⟨tail 266 (by decide), wordsAt_nil _ _⟩⟩
  obtain ⟨μ, h⟩ := execute (P := P) (c := true) entry (fun _ => linearIndependent_empty_type)
    rfl (located pre _ rest)
  obtain ⟨z, k, _, mem, le, ret, _⟩ := h.reaches (fun _ => false)
  have out := ret.result
  have bound : ticks true 0 0 (cvpBits (0 : Basis 0 0) 0).length = 297 := by
    rw [ticks_eq, WarmClear.sampled_ticks, extraTicks, WarmClear.Caches.both_rate]
    simp
  have a := out.left.scale
  have d := out.right.scale
  have l := (out.cached rfl).first.den
  have r := (out.cached rfl).second.den
  refine ⟨x,z,k,le.trans_eq bound,rfl,rfl,rfl,entry,mem,ret.pc,ret.live,
    ret.kept.marker.trans (high _ le_rfl), (show WordsAt z.mem 265 [0,0] from ret.again.wire) 0,
    (show WordsAt z.mem 265 [0,0] from ret.again.wire) 1,
    a.trans ?_, d.trans ?_, l.trans ?_, r.trans ?_, out.ports.free, ret.kept.clean⟩
  all_goals decide +kernel

/-- The nonzero host placement is arbitrary. A large gap separates the wire
from the allocation. Both supported bits give exact, different cache words. -/
theorem signed_coin (pre rest : Program) (old : Memory) (time peak : ℕ) :
    let P := pre ++ (code pre.length ++ rest)
    ∃ x : State, x.pc = pre.length ∧ x.time = time ∧ x.peak = peak ∧
      Source 265 300 line point x.mem ∧ (∀ i ≥ 300, x.mem i = old i) ∧
      ∀ bit : Bool, ∃ k z, z ∈ (run P k x).support ∧ z.pc = pre.length + 820 ∧
        z.halted = false ∧ z.mem 257 = old 257 ∧ (∀ i, 150 ≤ i → i ≤ 157 → z.mem i = old i) ∧
        z.mem 300 = Pilot.B.tag bit ∧ z.mem 307 = (bif bit then 1 else 0) ∧
        z.mem 219 = 308 ∧ z.mem 232 = 317 ∧ z.mem 233 = 328 ∧ z.mem 234 = 333 ∧
        WordsAt z.mem 328 (firstWords bit) ∧ WordsAt z.mem 333 (secondWords bit) ∧
        z.mem 224 = 274 ∧ z.mem 212 = 338 ∧ (∀ i ≥ 338, z.mem i = old i) := by
  intro P
  obtain ⟨s, src, high, marker, bank⟩ := fixture line point old 300 (by decide)
  let x : State := ⟨pre.length, s, false, time, peak⟩
  obtain ⟨μ, stage, _⟩ := dirty_stage (x := x) (P := P) (c := true) src
    (fun _ => line_rank) rfl (located pre _ rest)
  refine ⟨x,rfl,rfl,rfl,src,high,fun bit => ?_⟩
  have mem := fair_mem (fun _ : Fin 1 => bit)
  rw [← stage.law, PMF.mem_support_map_iff] at mem
  obtain ⟨e, he, tag⟩ := mem
  have ret := (stage.post e he).1
  have out := ret.result
  have l := (out.cached rfl).first.flat
  have r := (out.cached rfl).second.flat
  rw [line_queries, tag] at l r
  have tape := out.warm.input.tape 0
  have lift := out.lift 0
  rw [tag] at tape lift
  refine ⟨e.ticks, e.state, stage.segment.physical _ he, ret.pc, ret.live,
    (ret.old _ le_rfl (by decide)).trans marker,
    fun i lo hi => (ret.trial _ (by omega) (by omega)).trans (bank i lo hi),
    tape, lift, out.ptr.left, out.ptr.right, out.ptr.first, out.ptr.second, ?_, ?_,
    out.movement, out.ports.free, fun i hi => (ret.above i hi).trans (high i (by omega))⟩
  · change WordsAt e.state.mem 328 _ at l
    convert l using 1
    cases bit <;> decide +kernel
  · change WordsAt e.state.mem 333 _ at r
    convert r using 1
    cases bit <;> decide +kernel

/-- A signed two-by-three input has no independent columns. The complete
rank-free image nevertheless constructs both canonical shifted tables. -/
theorem rectangle (pre rest : Program) :
    let P := pre ++ (sampledCode pre.length ++ rest)
    ∃ x z : State, ∃ k, Entry 265 283 matrix target x.mem ∧ z ∈ (run P k x).support ∧
      z.pc = pre.length+465 ∧ z.halted = false ∧ z.mem 212 = 365 ∧ Guest.Clean 365 z.mem ∧
      WordsAt z.mem 296 [1,0,1] ∧ WarmClear.Cleared 299 matrix first z.mem ∧
      WarmClear.Cleared 332 matrix second z.mem := by
  intro P
  obtain ⟨s, src, high, _, _⟩ := fixture matrix target 0 283 (by decide)
  let x : State := ⟨pre.length, s, false, 0, 0⟩
  have entry : Entry 265 283 matrix target x.mem :=
    ⟨src.toPorts, le_rfl, by decide, src.wire, fun i hi => high i hi⟩
  obtain ⟨μ,h⟩ := execute (P := P) (c := false) entry (by simp) rfl (located pre _ rest)
  obtain ⟨z,k,_,mem,_,ret,_⟩ := h.reaches tags
  have l := ret.result.left
  have r := ret.result.right
  rw [example_queries] at l r
  have lift := Edge.rowAt_iff_words.mp ret.result.lift
  rw [show List.ofFn (bitLift tags) = [1,0,1] by decide +kernel] at lift
  exact ⟨x,z,k,entry,mem,ret.pc,ret.live,ret.result.ports.free,ret.kept.clean,lift,l,r⟩

/-- A zero-height input still consumes one independent bit for every
column. The two empty products occupy separate words after the lift. -/
theorem no_rows {n p F : ℕ} {B : Basis 0 n} {t : Fin 0 → ℚ} {x : State} {P : Program}
    (e : Entry p F B t x.mem) (live : x.halted = false)
    (here : At P x.pc (sampledCode x.pc)) (w : Tape n) :
    ∃ k z, z ∈ (run P k x).support ∧ z.pc = x.pc+465 ∧
      TapeRAM.Resident z.mem F w ∧ WordsAt z.mem (F+n+2) (List.ofFn (bitLift w)) ∧
      z.mem (F+2*n+2) = 1 ∧ z.mem (F+2*n+3) = 1 ∧
      z.mem 212 = ((F+2*n+4 : ℕ) : ℤ) ∧ Guest.Clean (F+2*n+4) z.mem := by
  obtain ⟨μ,h⟩ := execute (c := false) e (by simp) live (P := P) here
  obtain ⟨z,k,_,mem,_,ret,_⟩ := h.reaches w
  have out := ret.result
  have l := out.left.scale
  have r := out.right.scale
  have eq₁ : WarmClear.scaleAt (WarmClear.leftBase (shift F 0 n) n) 0 n = F+2*n+2 := by
    simp only [WarmClear.scaleAt, WarmClear.gramBase, WarmClear.scoreBase,
      WarmClear.leftBase, shift, Nat.zero_mul]; omega
  have eq₂ : WarmClear.scaleAt (WarmClear.rightBase (shift F 0 n) 0 n) 0 n = F+2*n+3 := by
    simp only [WarmClear.scaleAt, WarmClear.gramBase, WarmClear.scoreBase,
      WarmClear.rightBase, WarmClear.after_eq, WarmClear.leftBase, shift, Nat.zero_mul]; omega
  have top : cursor false F 0 n = F+2*n+4 := by simp [cursor, stop_eq]
  rw [eq₁] at l
  rw [eq₂] at r
  refine ⟨k,z,mem,ret.pc,out.warm.input.tape,Edge.rowAt_iff_words.mp out.lift,
    l.trans ?_,r.trans ?_,by rw [← top]; exact out.ports.free,by rw [← top]; exact ret.kept.clean⟩
  all_goals simp [Twice.inputDen_eq, CVPBase.Distance.denominator]

/-- In the zero-column case both cache images still run. The first target
is unchanged and the second is zero with denominator one. -/
theorem no_columns {m p F : ℕ} {B : Basis m 0} {t : Fin m → ℚ} {x : State} {P : Program}
    (e : Entry p F B t x.mem) (live : x.halted = false) (here : At P x.pc (code x.pc)) :
    ∃ k z, z ∈ (run P k x).support ∧ z.pc = x.pc+820 ∧
      WarmClear.Cleared (z.mem 219).toNat B t z.mem ∧
      WarmClear.Cleared (z.mem 232).toNat B 0 z.mem ∧
      z.mem (z.mem 233).toNat = (Twice.inputDen B t : ℤ) ∧ z.mem (z.mem 234).toNat = 1 ∧
      z.mem 212 = ((F+13*m+6 : ℕ) : ℤ) := by
  obtain ⟨μ,h⟩ := execute (c := true) e (fun _ => linearIndependent_empty_type) live (P := P) here
  let w : Tape 0 := Fin.elim0
  obtain ⟨z,k,_,mem,_,ret,_⟩ := h.reaches w
  have out := ret.result
  have eq : queries B t w = (t, 0) := by
    apply Prod.ext <;> funext i
    · rw [(WarmTargets.queries_row B t w i).1, WarmTargets.selected_zero]; simp
    · rw [(WarmTargets.queries_row B t w i).2, WarmTargets.selected_zero]; simp
  have left := out.left
  have right := out.right
  have l := (out.cached rfl).first.den
  have r := (out.cached rfl).second.den
  rw [eq] at left right l r
  have top : cursor true F m 0 = F+13*m+6 := by simp [cursor, finish_eq]; omega
  refine ⟨k,z,mem,ret.pc,?_,?_,?_,?_,?_⟩
  · rw [out.ptr.left, Int.toNat_natCast]; exact left
  · rw [out.ptr.right, Int.toNat_natCast]; exact right
  · rw [out.ptr.first, Int.toNat_natCast]; exact l
  · rw [out.ptr.second, Int.toNat_natCast]
    apply r.trans
    change (Twice.inputDen B 0 : ℤ) = 1
    simp [Twice.inputDen_eq, CVPBase.Distance.denominator]
  · rw [out.ports.free, top]

#print axioms no_rows
#print axioms no_columns
#print axioms empty
#print axioms signed_coin
#print axioms rectangle
end Boundary
end CVPRelease.HotSetup
