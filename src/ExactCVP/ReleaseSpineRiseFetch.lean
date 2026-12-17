import ExactCVP.ReleaseSpineRiseCounters

/-! # A contiguous scan into distinct registers with an explicit read interval -/

namespace CVPRelease.SpineRise

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open PickScan (Fraction power)
open Spine (Frame plan)
open SpineRAM (top record actual Stored)
open LinftySVP.Algorithm.Structured.Op renaming eval → opEval, instruction → opInstr,
  writeAddress → opWrite

variable {d lo hi : ℕ} {u v : Memory} {W : Window}

def fetchWrites (rs : List (Fin 256)) := insert 26 (rs.map Fin.val).toFinset

theorem mem_fetch {rs : List (Fin 256)} {q : ℕ} :
    q ∈ fetchWrites rs ↔ q = 26 ∨ q ∈ rs.map Fin.val := by
  simp only [fetchWrites, Finset.mem_insert, List.mem_toFinset]

theorem fetchWord_path (r : Fin 256) (reg : 26 < r.val)
    (low : 257 ≤ d) (left : lo ≤ d) (right : d < hi) (room : hi ≤ W.hi)
    (ptr : u 26 = (d : ℤ)) (one : u 23 = 1) (zero : u 25 = 0)
    (wd : bits (u d) ≤ (W.env 0).width) :
    ∃ v, Path W lo hi {26,r.val} (fetchWord r) u v 3 ∧
      v r.val = u d ∧ v 26 = ((d+1 : ℕ) : ℤ) := by
  have hw : ctl < W.hi := by change 256 < _; omega
  have ld := Build.load_run (E := {26,r.val}) (m := u) r r[26] d hw
    (by simp) ptr (by omega) wd
  let x := u.update r.val (u d)
  have eq : x r.val = u d := by simp [x]
  have keep (i : ℕ) (h : i ≤ 26) : x i = u i := by
    simp [x, Finsupp.update_apply, show i ≠ r.val by omega]
  have use := Build.add_run (E := {26,r.val}) (m := x) r r r[25] hw (by simp)
    (by rwa [eq]) (by change bits (x 25) ≤ _; rw [keep 25 (by decide), zero]; exact Nat.zero_le _)
  let y := x.update r.val (x r.val + x 25)
  have small (i : ℕ) (h : i ≤ 26) : y i = u i := by
    simp [y, Finsupp.update_apply, show i ≠ r.val by omega, keep i h]
  have py := (small 26 le_rfl).trans ptr
  have oy := (small 23 (by decide)).trans one
  have inc := Build.add_run (E := {26,r.val}) (m := y) r[26] r[26] r[23] hw
    (by simp) (by change bits (y 26) ≤ _; rw [py]; exact address_word (by omega))
    (by change bits (y 23) ≤ _; rw [oy]; exact WarmTargets.one_width W)
  have first : Path W lo hi {26,r.val} (.atom (.load r r[26])) u x 1 := by
    apply Path.atom _ ld
    refine ⟨?_,?_,by simp [Named.Op.lower,opInstr]⟩
    case refine_2 => simp [Named.Op.lower,opInstr,ptr]; omega
    intro q h high
    simp [Named.Op.lower, opInstr, memoryAddresses, ptr] at h
    omega
  have second : Path W lo hi {26,r.val} (.atom (.add r r r[25])) x y 1 := by
    apply Path.atom _ use
    refine ⟨?_,by simp [Named.Op.lower,opInstr],by simp [Named.Op.lower,opInstr]⟩
    intro q h high
    simp [Named.Op.lower, opInstr, memoryAddresses] at h
    omega
  refine ⟨_,first.seq (second.seq (Path.direct inc rfl rfl)), ?_, ?_⟩
  · change (y.update 26 (y 26 + y 23)) r.val = _
    simp [Finsupp.update_apply, reg.ne', y, eq, keep 25 (by decide), zero]
  · change (y.update 26 (y 26 + y 23)) 26 = _
    simp [py, oy]

theorem fetch_path (rs : List (Fin 256)) (ok : ∀ r ∈ rs, 26 < r.val)
    (unique : (rs.map Fin.val).Nodup) {xs : List ℤ} (len : rs.length = xs.length)
    (row : WordsAt u d xs) (wd : ∀ z ∈ xs, bits z ≤ (W.env 0).width)
    (low : 257 ≤ d) (left : lo ≤ d) (right : d+rs.length ≤ hi) (room : hi ≤ W.hi)
    (ptr : u 26 = (d : ℤ)) (one : u 23 = 1) (zero : u 25 = 0) :
    Exec W lo hi (fetchWrites rs) (fetch rs) u (3*rs.length)
      (fun v => rs.map (fun r => v r.val) = xs) := by
  induction rs generalizing d u xs with
  | nil =>
    have e := List.eq_nil_of_length_eq_zero len.symm
    exact ⟨_, Path.skip .., e.symm⟩
  | cons r rs ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      rw [List.map_cons, List.nodup_cons] at unique
      rw [List.length_cons] at right ⊢
      rw [List.length_cons, List.length_cons, Nat.succ.injEq] at len
      obtain ⟨head, tail⟩ := wordsAt_cons.mp row
      have good := ok _ List.mem_cons_self
      obtain ⟨b, first, out, next⟩ := fetchWord_path r good low left (by omega : d < hi) room
        ptr one zero (by rw [head]; exact wd x List.mem_cons_self)
      have rest : WordsAt b (d+1) xs := by
        intro i
        rw [first.frame (d+1+i.val) (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
        exact tail i
      have keep (i : ℕ) (lt : i < 26) : b i = u i :=
        first.frame _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
      obtain ⟨v, back, done⟩ := ih (fun a ha => ok a (List.mem_cons_of_mem _ ha)) unique.2 len rest
        (fun z hz => wd _ (List.mem_cons_of_mem _ hz)) (by omega) (by omega) (by omega)
        next ((keep 23 (by decide)).trans one) ((keep 25 (by decide)).trans zero)
      have sub : ({26,r.val} : Finset ℕ) ⊆ fetchWrites (r::rs) := by
        simp [Finset.insert_subset_iff, mem_fetch]
      have sub' : fetchWrites rs ⊆ fetchWrites (r::rs) := by
        intro i h
        simp only [mem_fetch, List.map_cons, List.mem_cons] at h ⊢
        tauto
      rw [show 3*(rs.length+1) = 3+3*rs.length by omega]
      refine ⟨_, (first.mono sub).seq (back.mono sub'), ?_⟩
      have neq : r.val ∉ fetchWrites rs := by rw [mem_fetch]; exact not_or.mpr ⟨good.ne',unique.1⟩
      simp only [List.map_cons, done, back.frame r.val neq, out, head]

theorem fetch_current {xs : List ℤ} (len : xs.length = 6)
    (row : WordsAt u d xs) (wd : ∀ z ∈ xs, bits z ≤ (W.env 0).width)
    (low : 257 ≤ d) (left : lo ≤ d) (right : d+6 ≤ hi) (room : hi ≤ W.hi)
    (ptr : u 26 = (d : ℤ)) (one : u 23 = 1) (zero : u 25 = 0) :
    Exec W lo hi (fetchWrites currentRegs) (fetch currentRegs) u 18
      (fun v => [v 170,v 171,v 172,v 173,v 174,v 175] = xs) :=
  fetch_path currentRegs (by simp [currentRegs]) (by decide) len.symm row wd low left right
    room ptr one zero

theorem fetch_parent {x y z : ℤ} (row : WordsAt u d [x,y,z])
    (wx : bits x ≤ (W.env 0).width) (wy : bits y ≤ (W.env 0).width)
    (wz : bits z ≤ (W.env 0).width)
    (low : 257 ≤ d) (left : lo ≤ d) (right : d+3 ≤ hi) (room : hi ≤ W.hi)
    (ptr : u 26 = (d : ℤ)) (one : u 23 = 1) (zero : u 25 = 0) :
    Exec W lo hi (fetchWrites parentRegs) (fetch parentRegs) u 9
      (fun v => [v 177,v 178,v 179] = [x,y,z]) :=
  fetch_path parentRegs (by simp [parentRegs]) (by decide) rfl row
    (by simp [wx, wy, wz]) low left right room ptr one zero

#print axioms fetch
#print axioms fetch_path
end CVPRelease.SpineRise
