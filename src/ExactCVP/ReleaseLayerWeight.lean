import ExactCVP.ReleaseLayerPrepare

/-! # One charged construction of the entire shared weight array -/
namespace CVPRelease.LayerWeight
open LinftySVP.Algorithm (Memory Program State bits)
open GramCore (Data Column)
open GramRebase (Represents)
open PickScan (Fraction)
open ForestArgs (Args Shape)
open Spec (Basis Coeff)
open LayerScale (Feed Prepared Value)
open FlagImage (Local)
open WindowTable (variance rawBits)

def program (pc : ℕ) := LayerScale.pre pc ++ WeightFrame.program (pc+57)

theorem length (pc : ℕ) : (program pc).length = 523 := by
  rw [program,List.length_append,LayerScale.pre_length,WeightFrame.length]

variable {m l k g ch i : ℕ} {s v z : State} {u : Memory} {P : Program} {x : Args}
    {p : Fraction} {Q : ℚ} {A : Basis m l} {t : Fin m → ℚ} {X : Data m l}
    {y : Column m} {D : ℤ} {xs : List (Coeff (l-k))}

def digits (x : Args) (p : Fraction) :=
  let a := SpineRise.target p x.n x.i
  bits a.num + bits a.den + 1

def cost (x : Args) (X : Data m l) (y : Column m) (D : ℤ)
    (g ch k : ℕ) (xs : List (Coeff (l-k))) (p : Fraction) (pc : ℕ) :=
  LayerScale.charge x p m k g ch xs.length D pc +
    (xs.length+1) * WeightFrame.feePoly x.f.size m l x.n xs.length.size
      (ScaledWeights.basisBits X y) (bits D) (WeightJoin.tableBits xs.get)
      (digits x p) (pc+57).size

theorem level (value : Value x p u) (pos : 0 < Q) (eq : (p.num:ℚ)/p.den = Q) :
    variance u = Pick.qSq Q x.n x.i ∧ 0 < variance u ∧ rawBits u = digits x p := by
  obtain ⟨r,hn⟩ := SpineRise.target_spec pos eq x.n x.i
  unfold variance rawBits
  rw [value.1,value.2]
  exact ⟨r.exactValue,div_pos (by exact_mod_cast hn) (by exact_mod_cast r.den),rfl⟩

structure Stored (x : Args) (X : Data m l) (y : Column m) (D : ℤ)
    (k : ℕ) (xs : List (Coeff (l-k))) (p : Fraction) (Q : ℚ) (s z : State) : Prop where
  result : WeightFrame.Result x.f X y D k xs (Pick.qSq Q x.n x.i) x.n z.mem
  earlier : ∀ i, 256 < i → i < x.f → z.mem i = s.mem i
  bank : ∀ i, (140 ≤ i ∧ i < 150) ∨ (160 ≤ i ∧ i < 200) → z.mem i = s.mem i
  shape : Shape x z.mem
  actual : Value x p z.mem
  clean : Guest.Clean (WeightFrame.frontier x.f m l k xs.length) z.mem

theorem store (ready : Prepared x X y D g ch k xs p s v)
    (run : WeightFrame.Execution P v z i x.f X y D k xs x.n)
    (eq : variance v.mem = Pick.qSq Q x.n x.i) :
    Stored x X y D k xs p Q s z := by
  have old (j : ℕ) (lo : 100 ≤ j) (hi : j ≤ 118) (other : j ≠ 113) : z.mem j = v.mem j := by
    have := run.high
    exact run.paid.frame j (by rw [WeightFrame.mem_writes];omega)
  refine ⟨eq ▸ run.result,?_,?_,?_,⟨run.frame.raw.1.trans ready.value.1,
    run.frame.raw.2.trans ready.value.2⟩,run.frame.clean ready.clean⟩
  · exact fun i lo hi => (run.frame.prior _ lo hi).trans (ready.frame _ (by omega))
  · exact fun i h => (run.frame.caller _ (by omega)).trans (ready.frame _ (by omega))
  · have r := ready.header
    cases r
    constructor <;> rw [old _ (by decide) (by decide) (by decide)] <;> assumption

theorem execute (h : Feed x X y D g ch k xs p s)
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (pos : 0 < Q) (eq : (p.num:ℚ)/p.den = Q)
    (site : Guest.Placed P s.pc (program s.pc)) :
    ∃ z, Local P s z (cost x X y D g ch k xs p s.pc) ∧
      z.pc = s.pc+523 ∧ Stored x X y D k xs p Q s z := by
  unfold program at site
  obtain ⟨v,pre,pc,ready⟩ := LayerScale.prepare h (Compile.placed_left site)
  have tail := Compile.placed_right site
  rw [LayerScale.pre_length,← pc] at tail
  obtain ⟨scale,positive,size⟩ := level ready.value pos eq
  obtain ⟨z,k',_,atHost⟩ := WeightFrame.placed h.layout ready.weight rep full h.cut
    (fun _ => positive) pre.live
  have run := atHost P tail
  have mem : z ∈ (LinftySVP.Algorithm.run P k' v).support := by rw [run.paid.returned];simp
  have second : Local P v z (WeightFrame.fee x.f X y D k xs x.n v) :=
    ⟨⟨k',Nat.le_of_add_le_add_left ((PublicCopy.live_ticks mem run.paid.live).trans
      run.paid.cost),run.paid.returned⟩,run.paid.cost,run.paid.live⟩
  rw [WeightFrame.fee,size,pc] at second
  exact ⟨z,pre.join second,by rw [run.paid.pc,WeightFrame.size,pc],store ready run scale⟩

#print axioms program
#print axioms length
#print axioms level
#print axioms store
#print axioms execute
end CVPRelease.LayerWeight
