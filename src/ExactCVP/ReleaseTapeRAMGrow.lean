import ExactCVP.ReleaseTapeRAMWidth

/-! # Exact execution of the two doubling loops -/

namespace CVPRelease.TapeRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {w : Window} {p N h J n i j D : ℕ} {m : LinftySVP.Algorithm.Memory} {a : Fin 256}

theorem grow_exact (lim : Limits w h J) (bound : D ≤ J) (fit : n ≤ 2^D)
    (split : i+j = D) (minimal : ∀ b, i ≤ b → b < D → 2^b < n)
    (reg : 202 ≤ a.val) (g : Growing m a n h i) :
    ∃ u, Steps w (grow a) m u (6*j+3) ∧ Growing u a n h D ∧
      SameOutside widthWrites m u ∧ PrefixIn (grow a) m (6*j+3) widthWrites := by
  have room : ctl < w.hi := Nat.lt_trans (by decide : ctl < 257) lim.room
  have ctrl : ctl ∈ widthWrites := by decide
  have fit' : n ≤ 2^J := fit.trans (Nat.pow_le_pow_right (by decide) bound)
  induction j generalizing m i with
  | zero =>
    have eq : i = D := by omega
    subst i
    have off : ¬0 < m 22 := by
      rw [g.test, sub_pos, Int.ofNat_lt]
      exact Nat.not_lt.mpr fit
    exact ⟨_, Steps.whileDone off room (g.test_word lim fit' bound), g.control,
      (SameOutside.refl widthWrites m).update ctrl 1, prefixIn_whileDone off ctrl⟩
  | succ j ih =>
    have on : 0 < m 22 := by
      rw [g.test, sub_pos, Int.ofNat_lt]
      exact minimal _ le_rfl (by omega)
    have ok := grow_ok lim fit' (by omega) reg g
    have body := Steps.block (growOps a) ok.safe
    have pre := prefixIn_block (growOps a) ok.safe ok.writes
    have frame := (evalBlock_frame ok.writes).update ctrl 1
    obtain ⟨u, rest, done, fr, wr⟩ := ih (i := i+1) (by omega)
      (fun b hb => minimal b (by omega)) ok.result.control
    rw [show 6*(j+1)+3 = 1+3+2+(6*j+3) by omega]
    exact ⟨u, Steps.whileMore on room (g.test_word lim fit' (by omega)) body rest,
      done, frame.trans fr, prefixIn_whileMore on ctrl body pre wr⟩

theorem compare_ok (lim : Limits w h (exponent (max N h)))
    (g : Growing m r[202] N h (exponent N)) (height : m 203 = (h : ℤ)) :
    Pilot.B.DrawBlock w compareHeight m widthWrites
      (fun u => Growing u r[203] h h (exponent N)) := by
  have room := lim.room
  have hh := lim.natural ((le_max_right N h).trans (exponent_fits (max N h)))
  have hcap : bits ((2 : ℤ)^exponent N) ≤ (w.env 0).width := by
    have power : (2:ℕ)^exponent N ≤ 2^exponent (max N h) :=
      Nat.pow_le_pow_right (by decide) (exponent_mono (le_max_left ..))
    rw [← Nat.cast_ofNat (n := 2) (R := ℤ), ← Nat.cast_pow]
    exact lim.natural power
  constructor
  · simp [compareHeight, safeBlock, safeOp, Named.Op.lower, Op.instruction,
      memoryAddresses, operands, g.power, height, hh, hcap]
    omega
  · simp [compareHeight, writesIn, Named.Op.lower, Op.writeAddress, widthWrites]
  · constructor <;> simp [compareHeight, evalBlock, Named.Op.lower, Op.eval,
      Finsupp.update_apply, height, g.power, g.ten, g.acc]

theorem width_exact (lim : Limits w h (exponent (max N h))) (args : WalkArgs m p N h) :
    ∃ u, Steps w widthText m u (widthTicks N h) ∧ Args u p (Walk.multiplierBits N h) ∧
      SameOutside widthWrites m u ∧ PrefixIn widthText m (widthTicks N h) widthWrites := by
  let I := exponent N
  let J := exponent (max N h)
  have pos : 1 ≤ I := exponent_pos _
  have le : I ≤ J := exponent_mono (le_max_left ..)
  have first := widthInit_ok lim args
  have init := Steps.block widthInit first.safe
  have initWr := prefixIn_block widthInit first.safe first.writes
  have minN : ∀ b, 1 ≤ b → b < I → 2^b < N :=
    fun b hb hlt => Nat.lt_of_not_ge fun cover => Nat.not_le_of_gt hlt ((exponent_le hb).mpr cover)
  obtain ⟨u, one, ok, fr, pre⟩ := grow_exact (i := 1) (j := I-1) lim le (exponent_fits N)
    (by omega) minN (by decide) first.result
  have fr₁ := (evalBlock_frame first.writes).trans fr
  have cmp := compare_ok lim ok ((fr₁ 203 (by decide)).trans args.height)
  have test := Steps.block compareHeight cmp.safe
  have testWr := prefixIn_block compareHeight cmp.safe cmp.writes
  have minh : ∀ b, I ≤ b → b < J → 2^b < h := by
    intro b hb hlt
    have hb' : 1 ≤ b := pos.trans hb
    have covered : N ≤ 2^b := (exponent_le hb').mp hb
    exact Nat.lt_of_not_ge fun fit => Nat.not_le_of_gt hlt
      ((exponent_le hb').mpr (max_le covered fit))
  obtain ⟨v, two, done, fr₂, pre₂⟩ := grow_exact (i := I) (j := J-I) lim le_rfl
    ((le_max_right N h).trans (exponent_fits (max N h))) (by omega) minh (by decide) cmp.result
  have total := fr₁.trans ((evalBlock_frame cmp.writes).trans fr₂)
  have ticks : widthTicks N h = widthInit.length +
      (6*(I-1)+3 + (compareHeight.length + (6*(J-I)+3))) := by
    change 6*J+6 = 5 + (6*(I-1)+3 + (1+(6*(J-I)+3)))
    omega
  rw [ticks]
  refine ⟨v, init.seq (one.seq (test.seq two)),
    ⟨(total 200 (by decide)).trans args.base, done.acc⟩, total, ?_⟩
  simpa only [Finset.union_self, widthText] using prefixIn_seq init initWr
    (prefixIn_seq one pre (prefixIn_seq test testWr pre₂))

theorem width_runs (lim : Limits w h (exponent (max N h))) (args : WalkArgs m p N h) :
    Runs w widthText m (widthTicks N h) widthWrites (fun u => Args u p (Walk.multiplierBits N h)) := by
  obtain ⟨u, steps, post, fr, pre⟩ := width_exact lim args
  exact ⟨u, _, steps, le_rfl, post, fr, pre⟩

/-- The two loops use the same power and accumulator. The second test
starts from the exponent reached by the first loop. -/
theorem width_image (pc : ℕ) : image widthText pc =
    [.const 20 2, .const 21 10, .const 201 13, .add 201 201 203, .sub 22 202 20,
     .jmpPos 22 (pc+8), .const 256 1, .jmpPos 256 (pc+13),
     .add 20 20 20, .add 201 201 21, .sub 22 202 20, .const 256 1, .jmpPos 256 (pc+5),
     .sub 22 203 20, .jmpPos 22 (pc+17), .const 256 1, .jmpPos 256 (pc+22),
     .add 20 20 20, .add 201 201 21, .sub 22 203 20, .const 256 1, .jmpPos 256 (pc+14)] := rfl

theorem width_reads {pc : ℕ} {op : Instr} (hop : op ∈ image widthText pc) :
    Reads widthReads m op := by
  rw [width_image] at hop
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Reads, sources, widthReads]

end CVPRelease.TapeRAM
