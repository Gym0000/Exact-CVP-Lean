import ExactCVP.ReleaseDigitRAMWords

/-! # Transport the local word checks through the real loop transfers -/

namespace CVPRelease.DigitRAM

open LinftySVP.Algorithm (bits Memory State Program run)
open LinftySVP.Algorithm.Structured (At fragment testState testState_pc transfer transfer_mem
  transfer_pc run_transfer)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib.Compose

variable {W : Window} {out n a k : ℕ} {m : Memory} {P : Program} {s : State}

theorem loop_words (lay : Layout W out n a) (start : Filling out n a k m) (hk : k ≤ n) :
    WordSafe (.whilePos ⟨21, by decide⟩ body) m (k*(12+3)+3) (dataBits out n a) := by
  induction k generalizing m with
  | zero =>
    rintro P s rfl live code
    have atLoop : At P s.pc (fragment ctl (.whilePos 21 (lowered body)) s.pc) := code
    obtain ⟨head, exitAt, _, _⟩ := atLoop.whileParts
    let x := testState 21 (s.pc+3) s
    have off : ¬0 < s.mem 21 := by rw [start.live.left]; simp
    have pc : x.pc = s.pc+1 := by simp [x, testState_pc, off]
    have exitCode : At P x.pc [.const ctl 1, .jmpPos ctl (s.pc + (lowered body).size + 5)] :=
      pc.symm ▸ exitAt
    have small : bits (s.mem 21) ≤ dataBits out n a := by
      rw [start.live.left]
      exact Nat.zero_le _
    exact (WordTrace.jump live head small).append (test_run live head)
      (WordTrace.transfer (s := x) rfl exitCode (data_one ..))
  | succ k ih =>
    rintro P s rfl live code
    have atLoop : At P s.pc (fragment ctl (.whilePos 21 (lowered body)) s.pc) := code
    obtain ⟨head, _, atBody, atBack⟩ := atLoop.whileParts
    let x := testState 21 (s.pc+3) s
    have on : 0 < s.mem 21 := by rw [start.live.left]; omega
    have pc : x.pc = s.pc+3 := by simp [x, testState_pc, on]
    have here : At P x.pc (fragment ctl (lowered body) x.pc) := pc.symm ▸ atBody
    let j : Fin n := ⟨k, hk⟩
    have index : j.rev.val = n-(k+1) := by simp [j, Fin.rev]
    have regs := start.live
    rw [← index] at regs
    have middle := body_words j.rev lay hk regs start.args.ordinal P x rfl rfl here
    obtain ⟨u, path, done⟩ := Filling.step j lay start
    obtain ⟨y, mem, ypc, running, spans⟩ := path.steps x rfl
    have backCode : At P y.pc [.const ctl 1, .jmpPos ctl s.pc] := by
      rw [ypc, pc]
      exact atBack
    let z := transfer ctl s.pc y
    have zm : z.mem = u.update ctl 1 := by rw [transfer_mem, mem]
    have zp : z.pc = s.pc := transfer_pc ..
    have later := ih (done.control lay) (Nat.le_of_succ_le hk) P z zm rfl (zp.symm ▸ code)
    have back := (WordTrace.transfer (running rfl) backCode (data_one ..)).append
      (run_transfer P ctl s.pc y (running rfl) backCode) later
    have small : bits (s.mem 21) ≤ dataBits out n a := by
      rw [start.live.left]
      exact data_address _ (hk.trans (Nat.le_add_left ..))
    rw [show (k+1)*(12+3)+3 = 1+(12+(2+(k*(12+3)+3))) by omega]
    exact (WordTrace.jump live head small).append (test_run live head)
      (middle.append (spans P rfl here _ le_rfl).run back)

/-- All actual operands and targets, even those omitted from the standard
instruction bound, satisfy the same limit for all caller placements. -/
theorem word_safe (sep : Separate out n) (args : Args out n a m) :
    WordSafe text m (ticks n) (dataBits out n a) := by
  have lay := concrete_layout sep a
  obtain ⟨x, path, live⟩ := init_exact lay args
  have start : Filling out n a n x :=
    ⟨args.keep sep (path.frame.mono Finset.subset_union_left), by simpa using live,
     fun _ hi => by omega⟩
  exact (init_words args).seq path.steps (loop_words lay start le_rfl)

theorem changed_word (sep : Separate out n) (args : Args out n a s.mem)
    (live : s.halted = false) (code : At P s.pc (program s.pc))
    (j : ℕ) (hj : j ≤ ticks n) (v : State) (hv : v ∈ (run P j s).support) (x : ℕ) :
    v.mem x = s.mem x ∨ bits (v.mem x) ≤ dataBits out n a :=
  (word_safe sep args P s rfl live code).changed j hj v hv x

#print axioms loop_words
#print axioms word_safe
#print axioms changed_word

end CVPRelease.DigitRAM
