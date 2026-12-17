import ExactCVP.ReleaseCleanJointSparse

/-! # A physical single-row input with three dictionaries of capacity 2^128 -/

namespace CVPRelease.CleanJoint

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU,
  run → execute, bits → bitCount, addressBits → addrBits
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open Split (IntTable)
open Spec (Basis Coeff)
open Represent (Bases Scaled ids ids_le)
open CleanList (representatives)
open TrimRAM (Params)
open Edge (ExactRun)

namespace Large

def fields : Params := ⟨0,0,1,0,1,0,0⟩
def bases (n : ℕ) := Represent.adjacent 258 1 0 n
def args (n : ℕ) := adjacent fields 258 1 0 n
def output (n : ℕ) := dest 258 1 0 n
def win (n : ℕ) := window fields 258 1 0 n 0

/-- The only high words initialized in this example are the original
zero coefficient row. The ambient dimension is zero. -/
noncomputable def entry (n : ℕ) (v : Mem) : Mem :=
  let B := bases n
  let c := args n
  let u := v.filter (fun i => ¬ (258 ≤ i ∧ i < 258+n))
  let a := (((u.update 210 0).update 211 n).update 212 B.matrix).update 213 B.target
  let b := ((a.update 214 B.source).update 215 1).update 216 B.work.scores
  let d := ((b.update 230 B.work.keys).update 231 B.work.last).update 232 B.work.winner
  let e := ((d.update 233 B.work.best).update 234 B.work.out).update 235 B.dest
  let f := (((e.update 240 0).update 241 0).update 242 1).update 243 0
  (((f.update 244 1).update 245 c.scores).update 246 c.ids).update 247 (output n)

theorem high (n : ℕ) (v : Mem) (i : ℕ) (hi : 258 ≤ i) :
    entry n v i = if i < 258+n then 0 else v i := by
  have ne (r : ℕ) (h : r ≤ 247) : i ≠ r := by omega
  simp [entry, Finsupp.update_apply, ne, Finsupp.filter_apply, hi]
  split_ifs <;> first | rfl | omega

theorem input (n : ℕ) (v : Mem) :
    Input (bases n) (args n) (output n) (0 : IntTable 0 n) 0 [0] (entry n v) := by
  refine ⟨⟨⟨?_, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩, ?_⟩, ?_⟩
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp [entry, Finsupp.update_apply]
  · intro i j
    have zero : i.val = 0 := by have : i.val < 1 := i.isLt; omega
    have src : (bases n).source = 258 := by simp [bases, Represent.adjacent]
    rw [zero, Nat.zero_mul, Nat.add_zero, src, high _ _ _ (by omega), ite_eq_left (by omega)]
    change Fin 1 at i
    fin_cases i
    rfl
  · constructor <;> simp [entry, Finsupp.update_apply]
  · constructor <;> simp [entry, Finsupp.update_apply, args, adjacent, fields]

theorem zero_key (n : ℕ) : ParityKeys.key (0 : Coeff n) = 0 := by
  simp only [ParityKeys.key, ParityKeys.suffix, List.drop_zero]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, ParityKeys.encode]
    change ParityKeys.encode (List.ofFn (0 : Coeff n)) +
      ParityKeys.encode (List.ofFn (0 : Coeff n)) + 0 % 2 = 0
    rw [ih]
    rfl

theorem sparse128 {s : CPU} {P : Prog} (v : Mem) (mem : s.mem = entry 128 v)
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) :
    let B := bases 128
    let c := args 128
    let dst := output 128
    let X : IntTable 0 128 := 0
    let A : Basis 0 128 := 0
    ∃ z k, Placed (win 128) (s.pc+320) B c dst A 0 X 0 [0] P s z k ∧
      z.mem 41 = 1 ∧ TrimRAM.readRows 128 z.mem = [0] ∧
      (writes B c dst A 0 X 0 [0]).card ≤ 385 ∧
      ∀ j ≤ k, ∀ b ∈ (execute P j s).support, ∀ r, 0 < r → r < 2^128 →
        b.mem (B.work.last+r) = v (B.work.last+r) ∧
        b.mem (B.work.winner+r) = v (B.work.winner+r) ∧
        b.mem (B.work.best+r) = v (B.work.best+r) := by
  have l : Layout (win 128) (bases 128) (args 128) (output 128) 1 0 128 :=
    adjacent_layout (c := fields) (p := 258) (by decide) le_rfl
  have data : Input (bases 128) (args 128) (output 128) (0 : IntTable 0 128) 0 [0] s.mem :=
    mem.symm ▸ input 128 v
  have fit : Represent.Fits 0 (0 : IntTable 0 128) 0 [0] := by
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    intro i _
    change Fin 1 at i
    fin_cases i
    exact Nat.le_refl 0
  have scale : Scaled (0 : Basis 0 128) 0 (args 128).e 0 0 :=
    ⟨by decide, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  obtain ⟨z, k, h, count, rows, _, bound, sparse⟩ :=
    singleton_placed 0 l data fit le_rfl scale (by decide) (by norm_num [margin, args, adjacent, fields]) live code
  refine ⟨z, k, h, count, rows, bound, ?_⟩
  intro j hj b hb r pos small
  have eq := sparse j hj b hb r small (by rw [zero_key]; exact Nat.ne_of_lt pos)
  have keep (a : ℕ) (ha : 258+128 ≤ a) : s.mem (a+r) = v (a+r) := by
    rw [mem, high _ _ _ (by omega), ite_eq_right (by omega)]
  rw [keep _ (by decide), keep _ (by decide), keep _ (by decide)] at eq
  exact eq

#print axioms high
#print axioms input
#print axioms sparse128

end Large

end CVPRelease.CleanJoint
