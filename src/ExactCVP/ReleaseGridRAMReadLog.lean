import ExactCVP.ReleaseGridRAMTraffic

/-! # Exact load order with variable halving and comparison costs -/

namespace CVPRelease.GridRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open Edge (ExactRun Observed Log)
open Chunks (indirect blockLog)

variable {W : Window} {s u : Memory} {m n g d j i a : ℕ} {q : Grid.Width}

open Chunks (Access Follows)
open LinftySVP.Algorithm (run_one)

variable {t : Text} {E : Finset ℕ} {k p : ℕ} {xs : List ℤ}

theorem done_observed (off : ¬0 < s 33) :
    Observed (.whilePos r[33] t) s [none, none, none] := by
  intro P x hm live placed
  have atLoop : At P x.pc (fragment ctl (.whilePos 33 (lowered t)) x.pc) := placed
  obtain ⟨head, exitAt, _, _⟩ := atLoop.whileParts
  let v := testState 33 (x.pc+3) x
  have pc : v.pc = x.pc+1 := by simp [v, LinftySVP.Algorithm.Structured.testState_pc, hm, off]
  have placedExit : At P v.pc [.const ctl 1, .jmpPos ctl (x.pc+(lowered t).size+5)] :=
    pc.symm ▸ exitAt
  exact (Follows.jump head).append (test_run live head) (Follows.transfer (s := v) rfl placedExit)

theorem more_observed {body tail : Log} (on : 0 < s 33)
    (path : ExactRun W t s u body.length E) (part : Observed t s body)
    (rest : Observed (.whilePos r[33] t) (u.update ctl 1) tail) :
    Observed (.whilePos r[33] t) s ([none] ++ (body ++ ([none,none] ++ tail))) := by
  intro P x hm live placed
  have atLoop : At P x.pc (fragment ctl (.whilePos 33 (lowered t)) x.pc) := placed
  obtain ⟨head, _, mid, back⟩ := atLoop.whileParts
  let v := testState 33 (x.pc+3) x
  have pc : v.pc = x.pc+3 := by simp [v, LinftySVP.Algorithm.Structured.testState_pc, hm, on]
  have inside : At P v.pc (fragment ctl (lowered t) v.pc) := pc.symm ▸ mid
  obtain ⟨y, mem, ypc, running, spans⟩ := path.steps v hm
  have ret : At P y.pc [.const ctl 1, .jmpPos ctl x.pc] := by rw [ypc, pc]; exact back
  let z := transfer ctl x.pc y
  have zmem : z.mem = u.update ctl 1 := by rw [LinftySVP.Algorithm.Structured.transfer_mem, mem]
  have zpc : z.pc = x.pc := transfer_pc ..
  have later := rest P z zmem rfl (zpc.symm ▸ placed)
  have bottom := (Follows.transfer (running rfl) ret).append
    (run_transfer P ctl x.pc y (running rfl) ret) later
  exact (Follows.jump head).append (test_run live head)
    ((part P v hm rfl inside).append (spans P rfl inside _ le_rfl).run bottom)

/-- One transfer per iteration. The number of intervening direct ticks
is allowed to depend on the data and the loop index. -/
theorem Traffic.countdown {I : ℕ → Memory → Prop} {f : ℕ → Access}
    (room : 256 < W.hi) (ctrl : ctl ∈ E) (len : n ≤ W.hi)
    (test : ∀ j s, I j s → s 33 = (j : ℤ))
    (stable : ∀ j s, I j s → I j (s.update ctl 1))
    (step : ∀ j s, j < n → I (j+1) s → Traffic W t s k E (I j) [f j])
    (start : I n s) :
    Traffic W (.whilePos r[33] t) s (n*(k+3)+3) E (I 0) ((List.range n).reverse.map f) := by
  suffices go : ∀ a ≤ n, ∀ v, I a v →
      Traffic W (.whilePos r[33] t) v (a*(k+3)+3) E (I 0) ((List.range a).reverse.map f) from
    go n le_rfl s start
  intro a
  induction a with
  | zero =>
    intro _ v hv
    have zero : v 33 = 0 := test _ _ hv
    have off : ¬0 < v 33 := by omega
    have small : bits (v 33) ≤ (W.env 0).width := by rw [zero]; exact Nat.zero_le _
    exact ⟨_, [none,none,none], ⟨Steps.whileDone off room small,
      (SameOutside.refl E v).update ctrl 1, prefixIn_whileDone off ctrl⟩, by simp,
      stable _ _ hv, done_observed off, rfl⟩
  | succ a ih =>
    intro ha v hv
    have eq := test _ _ hv
    have on : 0 < v 33 := by omega
    have small : bits (v 33) ≤ (W.env 0).width := eq ▸ address_word (ha.trans len)
    obtain ⟨w, body, p₁, h₁, out, o₁, e₁⟩ := step a v ha hv
    obtain ⟨u, tail, p₂, h₂, done, o₂, e₂⟩ := ih (Nat.le_of_succ_le ha) _ (stable _ _ out)
    refine ⟨u, [none] ++ (body ++ ([none,none] ++ tail)), ?_, ?_, done,
      more_observed on p₁ o₁ o₂, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil]
      rw [show 0+1+(body.length+(0+1+1+tail.length)) = 1+body.length+2+tail.length by omega]
      exact ⟨Steps.whileMore on room small p₁.steps p₂.steps, (p₁.frame.update ctrl 1).trans p₂.frame,
        prefixIn_whileMore on ctrl p₁.steps p₁.writes p₂.writes⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, Nat.succ_mul]
      omega
    · rw [List.filterMap_append, List.filterMap_append, List.filterMap_append, e₁, e₂,
        List.range_succ, List.reverse_append, List.map_append]
      rfl

/-- Total lookup used only in the description of the read trace. -/
def sourceWord : List ℤ → ℕ → ℤ
  | [], _ => 0
  | z :: _, 0 => z
  | _ :: zs, i+1 => sourceWord zs i

theorem sourceWord_eq (hi : i < xs.length) : sourceWord xs i = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons z zs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (Nat.lt_of_succ_lt_succ hi)

/-- The index is always in range in the schedule below. -/
def readAt (p : ℕ) (xs : List ℤ) (i : ℕ) : Access := .read (p+i) (sourceWord xs i)

def reads (p : ℕ) (xs : List ℤ) := (List.range xs.length).reverse.map (readAt p xs)

theorem fetch_traffic (high : 257 < p) (top : p+xs.length ≤ W.hi)
    (hj : j < xs.length) (fit : bits xs[j] ≤ (W.env 0).width) (h : Reading p xs (j+1) s) :
    Traffic W (block fetchOps) s 3 {20,33,34}
      (fun v => v 33 = (j : ℤ) ∧ v 20 = xs[j]) [readAt p xs j] := by
  obtain ⟨v, path, out⟩ := fetch_exact high top hj fit h
  refine ⟨v, [none,none,some (readAt p xs j)], path, le_rfl, out, ?_, rfl⟩
  apply Observed.ops _ (by simp [fetchOps, Named.Op.lower])
  have eff : ((p:ℤ)+j).toNat = p+j := by omega
  have ne₁ : p+j ≠ 33 := by omega
  have ne₂ : p+j ≠ 34 := by omega
  simp [fetchOps, blockLog, Named.Op.lower, instruction, eval, indirect, Finsupp.update_apply,
    h.src, h.one, h.left, eff, ne₁, ne₂, readAt, sourceWord_eq hj, wordsAt_get h.data j hj]

theorem round_traffic (high : 257 < p) (top : p+xs.length ≤ W.hi)
    (fit : g+2 ≤ (W.env 0).width) (bound : widest xs ≤ g)
    (hj : j < xs.length) (h : Reading p xs (j+1) s) :
    Traffic W scanBody s (7*g+26) scanWrites (Reading p xs j) [readAt p xs j] := by
  have room : 256 < W.hi := by omega
  have wz := widest_le.mp bound _ (List.getElem_mem hj)
  have wa : widest (xs.drop (j+1)) ≤ g :=
    widest_le.mpr fun z hz => widest_le.mp bound z (List.mem_of_mem_drop hz)
  have fetch := fetch_traffic high top hj (wz.trans (by omega)) h
  have path := fetch.seq fun v fv hv =>
    (Traffic.of_direct (measure_run room fit wz hv.2) (fun _ => rfl)).seq fun _ fw hw =>
      Traffic.of_direct ((max_run room (by omega : g+1 ≤ (W.env 0).width)
        ((Setup.size_self _).trans wa) ((Setup.size_self _).trans wz)
        ((fw 24 (by decide)).trans ((fv 24 (by decide)).trans h.acc)) hw).result
          fun _ fu hu => And.intro ((fu 33 (by decide)).trans ((fw 33 (by decide)).trans hv.1)) hu)
        (fun _ => rfl)
  apply path.mono (by decide) (by omega)
  rintro v fr ⟨left, acc⟩
  refine ⟨scan_frame high h.data (frame_mono fr (by decide)),
    (fr 211 (by decide)).trans h.src, (fr 37 (by decide)).trans h.one, left, ?_⟩
  rw [widest_step xs hj]
  exact acc

theorem scan_traffic (A : Basis m n) (high : 257 < p) (top : p+2*(m*n) ≤ W.hi)
    (fit : m+n+Grid.entryBits A+2 ≤ (W.env 0).width) (args : Args m n p d s)
    (data : WordsAt s p (fields A)) :
    Traffic W scanText s (scanTicks m n (Grid.entryBits A)) scanWrites
      (fun v => v 24 = (Grid.entryBits A : ℤ)) (reads p (fields A)) := by
  have endp : p+(fields A).length ≤ W.hi := by rwa [fields_length]
  have start := start_run high endp (by omega : m+n ≤ (W.env 0).width) args (fields_length A) data
  have path := (Traffic.of_direct start (fun _ => rfl)).seq fun _ _ h =>
    Traffic.countdown (I := Reading p (fields A)) (f := readAt p (fields A))
      (by omega) (by decide) (by omega) (fun _ _ r => r.left) (fun _ _ => Reading.control high)
      (fun _ _ hj => round_traffic high endp (by omega : Grid.entryBits A+2 ≤ (W.env 0).width)
        (fields_bits A).le hj) h
  apply path.mono (by decide) ?_
  · intro v _ h
    simpa only [List.drop_zero, fields_bits] using h.acc
  · rw [fields_length, scanTicks, show 7*Grid.entryBits A+26+3 = 7*Grid.entryBits A+29 by omega]

theorem prepare_traffic (A : Basis m n) (high : 257 < p) (top : p+2*(m*n) ≤ W.hi)
    (fit : wordBound m n (Grid.entryBits A) ≤ W.width)
    (args : Args m n p d s) (data : WordsAt s p (fields A)) :
    Traffic W prepare s (prepTicks m n (Grid.entryBits A)) prepWrites
      (Header m n (Grid.entryBits A)) (reads p (fields A)) := by
  have wide : wordBound m n (Grid.entryBits A) ≤ (W.env 0).width :=
    fit.trans (by simp [Window.env]; omega)
  have small : m+n+Grid.entryBits A+2 ≤ (W.env 0).width := by unfold wordBound at wide; omega
  have path := (scan_traffic A high top small args data).seq fun _ fr v =>
    Traffic.of_direct (params_run (by omega) wide ((fr 210 (by decide)).trans args.rows)
      ((fr 213 (by decide)).trans args.cols) v) (fun _ => rfl)
  rwa [List.append_nil] at path

#print axioms prepare_traffic

end CVPRelease.GridRAM
