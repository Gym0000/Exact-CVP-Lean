import ExactCVP.ReleaseWinnerRAMBudget

namespace CVPRelease.WinnerRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open StableLast (Area)
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, bits → bitCount,
  addressBits → addrBits, run → execute
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → opWrite

/-! # Carry the sharper price along the very same execution as Runs -/

variable {W : Window} {r : Fin 256} {body : Text} {m v : Mem} {j k : ℕ}

theorem meter_done (off : ¬0 < m r.val) (room : ctl < W.hi)
    (word : bitCount (m r.val) ≤ operandWidth W) : Metered W (.whilePos r body) m 3 := by
  intro P s hm live placed L limit
  have whileAt : AtPC P s.pc (codeAt ctl (.whilePos r.val (lowered body)) s.pc) := by
    simpa only [Named.Stmt.lower, bank_address_zero] using placed
  obtain ⟨head, exitAt, _, _⟩ := whileAt.whileParts
  let x := testState r.val (s.pc+3) s
  have pc : x.pc = s.pc+1 := by simp [x, LinftySVP.Algorithm.Structured.testState_pc, hm, off]
  have transferAt : AtPC P x.pc [.const ctl 1, .jmpPos ctl (s.pc+(lowered body).size+5)] :=
    pc.symm ▸ exitAt
  change s.pc+((lowered body).size+5) ≤ L at limit
  exact join_meter (test_run live head)
    (meter_jump head (r.isLt.trans room) (by omega) (by rwa [hm]))
    (meter_transfer (s := x) rfl transferAt room (by omega))

theorem meter_more (on : 0 < m r.val) (room : ctl < W.hi)
    (word : bitCount (m r.val) ≤ operandWidth W) (path : Steps W body m v k)
    (one : Metered W body m k) (tail : Metered W (.whilePos r body) (v.update ctl 1) j) :
    Metered W (.whilePos r body) m (1+k+2+j) := by
  intro P s hm live placed L limit
  have whileAt : AtPC P s.pc (codeAt ctl (.whilePos r.val (lowered body)) s.pc) := by
    simpa only [Named.Stmt.lower, bank_address_zero] using placed
  obtain ⟨head, _, atBody, atBack⟩ := whileAt.whileParts
  let x := testState r.val (s.pc+3) s
  have pc : x.pc = s.pc+3 := by simp [x, LinftySVP.Algorithm.Structured.testState_pc, hm, on]
  have bodyAt : AtPC P x.pc (codeAt ctl (lowered body) x.pc) := pc.symm ▸ atBody
  obtain ⟨y, hy, ypc, running, span⟩ := path x hm
  have backAt : AtPC P y.pc [.const ctl 1, .jmpPos ctl s.pc] := by
    rw [ypc, pc]
    exact atBack
  let back := transfer ctl s.pc y
  have backMem : back.mem = v.update ctl 1 := by rw [LinftySVP.Algorithm.Structured.transfer_mem, hy]
  have backPC : back.pc = s.pc := transfer_pc ..
  have loopAt : AtPC P back.pc (codeAt ctl (lowered (.whilePos r body)) back.pc) :=
    backPC.symm ▸ placed
  have big : s.pc+((lowered body).size+5) ≤ L := limit
  have jump := meter_jump (W := W) (L := L) head (r.isLt.trans room) (by omega) (by rwa [hm])
  simpa only [Nat.add_assoc] using
    join_meter (test_run live head) jump
      (join_meter (span P rfl bodyAt L (by omega)).run (one P x hm rfl bodyAt L (by omega))
        (join_meter (run_transfer P ctl s.pc y (running rfl) backAt)
          (meter_transfer (running rfl) backAt room (by omega))
          (tail P back backMem rfl loopAt L (backPC ▸ limit))))

/-- The witnesses of Compose.Runs with an additional per-fetch guarantee.
The tick witness is shared by Steps, PrefixIn and the operand certificate. -/
def Costed (W : Window) (t : Text) (m : Mem) (cap : ℕ) (E : Finset ℕ)
    (post : Mem → Prop) : Prop :=
  ∃ v k, Steps W t m v k ∧ k ≤ cap ∧ post v ∧ SameOutside E m v ∧ PrefixIn t m k E ∧
    Metered W t m k

namespace Costed

variable {t a b : Text} {E F : Finset ℕ} {post next : Mem → Prop}

theorem runs (h : Costed W t m k E post) : Runs W t m k E post := by
  obtain ⟨v, l, path, le, value, fr, pre, _⟩ := h
  exact ⟨v, l, path, le, value, fr, pre⟩

theorem mono (h : Costed W t m k E post) (sub : E ⊆ F) (budget : k ≤ j)
    (value : ∀ v, SameOutside E m v → post v → next v) : Costed W t m j F next := by
  obtain ⟨v, l, path, le, hv, fr, pre, meter⟩ := h
  exact ⟨v, l, path, le.trans budget, value _ fr hv, fr.mono sub, prefixIn_mono pre sub, meter⟩

theorem result (h : Costed W t m k E post)
    (value : ∀ v, SameOutside E m v → post v → next v) : Costed W t m k E next :=
  h.mono (Finset.Subset.refl _) le_rfl value

theorem seq (first : Costed W a m k E post)
    (second : ∀ v, SameOutside E m v → post v → Costed W b v j F next) :
    Costed W (.seq a b) m (k+j) (E ∪ F) next := by
  obtain ⟨s, l, path, le, hs, fr, pre, price⟩ := first
  obtain ⟨v, n, tail, hn, hv, rest, writes, meter⟩ := second s fr hs
  exact ⟨v, l+n, path.seq tail, Nat.add_le_add le hn, hv, fr.union_trans rest,
    prefixIn_seq path pre writes, price.seq path meter⟩

theorem seq_same (first : Costed W a m k E post)
    (second : ∀ v, SameOutside E m v → post v → Costed W b v j E next) :
    Costed W (.seq a b) m (k+j) E next := by
  simpa only [Finset.union_self] using first.seq second

theorem block (ops : Ops) (safe : safeBlock W ops m) (written : writesIn E ops m)
    (value : post (evalBlock ops m)) (basic : simple ops = true) :
    Costed W (LinftySVP.Layered.block ops) m ops.length E post :=
  ⟨_, _, Steps.block ops safe, le_rfl, value, evalBlock_frame written,
    prefixIn_block ops safe written, meter_block ops safe basic⟩

theorem countdown {n t : ℕ} {I : ℕ → Mem → Prop}
    (room : ctl < W.hi) (ctrl : ctl ∈ E) (hi : n ≤ W.hi) (init : I n m)
    (counter : ∀ j s, I j s → s r.val = (j : ℤ))
    (stable : ∀ j s, I j s → I j (s.update ctl 1))
    (round : ∀ j s, j < n → I (j+1) s → Costed W body s t E (I j)) :
    Costed W (.whilePos r body) m (n*(t+3)+3) E (I 0) := by
  induction n generalizing m with
  | zero =>
    have zero : m r.val = 0 := by simpa using counter _ _ init
    have off : ¬0 < m r.val := by omega
    have wide : bitCount (m r.val) ≤ (W.env 0).width := by rw [zero]; exact Nat.zero_le _
    exact ⟨_, 3, Steps.whileDone off room wide, by simp, stable _ _ init,
      (SameOutside.refl E m).update ctrl 1, prefixIn_whileDone off ctrl, meter_done off room wide⟩
  | succ n ih =>
    have on : 0 < m r.val := by rw [counter _ _ init]; omega
    have wide : bitCount (m r.val) ≤ (W.env 0).width := by
      rw [counter _ _ init]
      exact address_word hi
    obtain ⟨v, k, path, hk, value, fr, writes, meter⟩ := round n m (by omega) init
    obtain ⟨z, l, tail, hl, final, rest, pre, more⟩ := ih (by omega) (stable _ _ value)
      (fun j s hj => round j s (by omega))
    refine ⟨z, 1+k+2+l, Steps.whileMore on room wide path tail, ?_, final,
      (fr.update ctrl 1).trans rest, prefixIn_whileMore on ctrl path writes pre,
      meter_more on room wide path meter more⟩
    rw [Nat.succ_mul]
    omega

end Costed

#print axioms Costed.runs
#print axioms Costed.countdown

end CVPRelease.WinnerRAM
