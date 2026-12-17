import ExactCVP.ReleaseKernelRAMScan

/-! # The scalar call, coefficient width and branch test -/

namespace CVPRelease.KernelRAM

open LinftySVP.Algorithm (Memory bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GDD.External.GFH (Residues)
open Edge (ExactRun)

variable {W : Window} {s u : Memory} {p q n P : ℕ} {z : Residues n P}

theorem test_exact {g : ℕ} (l : Layout W p q n) (rank : s 210 = n)
    (gcd : s 33 = g) (hg : bits (s 33) ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block testOps) s u 3 {45,46} ∧
      u 45 = 1 ∧ u 46 = gate n g := by
  have room := l.room
  have wn : addressBits n ≤ (W.env 0).width := address_word l.rank
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have div : bits ((1 : ℤ) / s 33) ≤ (W.env 0).width := by
    rw [gcd, ← Int.natCast_one, ← Int.natCast_ediv]
    exact address_word ((Nat.div_le_self 1 g).trans (by omega))
  have safe : safeBlock W testOps s := by
    simp [testOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      operands, memoryAddresses, Finsupp.update_apply, rank]
    omega
  have wr : writesIn {45,46} testOps s := by
    simp [testOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock testOps safe wr, ?_⟩
  simp [testOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, rank,
    gcd, gate, Int.natCast_ediv]

/-- Operands for the matrix loop. In particular 34 is a signed coefficient. -/
structure Ready (p q : ℕ) (z : Residues n P) (j : ℕ) (c : ℤ) (s : Memory) : Prop where
  input : Input p q z s
  idx : s 227 = j
  coef : s 34 = c
  one : s 45 = 1

structure Tested (p q : ℕ) (z : Residues n P) (s : Memory) : Prop where
  ready : Ready p q z (choice z).1 (Nat.gcdA (choice z).2 P) s
  small : bits (s 34) ≤ 2*P.size + 2
  test : s 46 = gate n ((choice z).2.gcd P)

theorem Tested.wide [NeZero P] (l : Layout W p q n) (h : Tested p q z s) :
    bits (s 46) ≤ (W.env 0).width := by
  rw [h.test, gate_eq n (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne P)))]
  split
  · exact address_word l.rank
  · exact Nat.zero_le _

theorem scalar_exact [NeZero P] (l : Layout W p q n) (h : Cursor p q z 0 s)
    (hw : width P.size ≤ W.width) :
    ∃ v u k, ExactRun W Scalar.bezCore s v k scratch ∧ k ≤ 22 + 30*P.size ∧
      ExactRun W (block testOps) v u 3 scratch ∧ Tested p q z u := by
  let x := (choice z).2
  have bx : x.size ≤ P.size := Nat.size_le_size (choice_bounds z).2
  have meter : Scalar.zzMeter ((x : ℤ),(P : ℤ)) ≤ 2*P.size + 2 := by
    change x.size + 1 + (P.size + 1) ≤ _
    omega
  have inside := enough hw
  obtain ⟨idx, arg⟩ := h.first.done
  obtain ⟨v,k,bz,rate,g,a,_,wg,wa,_⟩ :=
    Scalar.bezCore_run (w := W) (x : ℤ) (P : ℤ) arg h.second l.room (meter.trans (by omega))
  have path : ExactRun W Scalar.bezCore s v k temps := ⟨bz.steps, bz.frame, bz.prefixIn⟩
  have path' := path.enlarge (F := scratch) (Finset.subset_insert ..)
  have input := h.input.keep l (path'.frame.mono Finset.subset_union_left)
  have gv : v 33 = (x.gcd P : ℤ) := g
  have av : v 34 = Nat.gcdA x P := a
  obtain ⟨u,check,one,test⟩ := test_exact l input.rank gv (wg.trans (meter.trans (by omega)))
  have check' := check.enlarge (F := scratch) (by
    intro i hi
    simp at hi
    rw [mem_scratch]
    omega)
  have keep := input.keep l (check'.frame.mono Finset.subset_union_left)
  have ij := (check.frame 227 (by decide)).trans
    ((path.frame 227 (by simp [temps])).trans idx)
  have cu := check.frame 34 (by decide)
  have size : (x : ℤ).natAbs.size ≤ P.size := bx
  exact ⟨v,u,k,path',rate.trans (by omega),check',⟨keep,ij,cu.trans av,one⟩,
    by rw [cu]; exact wa.trans meter, test⟩

theorem select_exact [NeZero P] (l : Layout W p q n) (h : Input p q z s)
    (hw : width P.size ≤ W.width) :
    ∃ u k, ExactRun W select s u k scratch ∧ k ≤ selectTicks n P.size ∧ Tested p q z u := by
  obtain ⟨v, start, done⟩ := scan_exact l h hw
  obtain ⟨_,u,k,bz,rate,check,t⟩ := scalar_exact l done hw
  exact ⟨u,_,start.seq (bz.seq check),by unfold selectTicks; omega,t⟩

#print axioms scalar_exact
#print axioms select_exact

end CVPRelease.KernelRAM

