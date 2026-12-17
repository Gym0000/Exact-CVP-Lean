import ExactCVP.ReleaseAuxRowsInput

/-! # A caller interface before choosing any forest header -/

namespace CVPRelease.AuxRows

open LinftySVP.Algorithm (Memory State Program bits addressBits run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber (Maps)
open EndLeaf (Request)
open GramRebase (Represents cache)
open ShearRAM (rowLen batchText batchTicks batchWrites)

open CVPBase (gsCoordinate gsCoeff)
open ForestLoop (Batch)
open FreshForest (Ports Chart)

variable {n m c d r j src F : ℕ} {A : Spec.Basis m n} {t : Fin m → ℚ}
    {hk : c ≤ n} {u v : Memory}

/-- The exact rational encoding of one untransformed auxiliary row.
All coordinates at or before the current coordinate are encoded as 0/1. -/
def rationalRow (A : Spec.Basis m n) (t : Fin m → ℚ) (i : Fin n) : List ℤ :=
  let proj := fun v => RationalChart.Exact.div
    (RationalChart.Exact.dot (RationalChart.Exact.gs A i) v) (RationalChart.Exact.lengthSq A i)
  CenterRAM.rowWords (proj t) (CenterBits.laterRow i (fun j => proj (fun l => A l j)))

def rationalRows (A : Spec.Basis m n) (t : Fin m → ℚ) (hk : c ≤ n) : List ℤ :=
  (List.ofFn fun i : Fin c => rationalRow A t (i.rev.castLE hk)).foldr (· ++ ·) []

theorem rationalRows_eq :
    rationalRows A t hk = (List.ofFn fun i : Fin c => rationalRow A t (i.rev.castLE hk)).flatten := by
  have join (xs : List (List ℤ)) : xs.foldr (· ++ ·) [] = xs.flatten := by
    induction xs with
    | nil => rfl
    | cons a xs ih => rw [List.foldr_cons, List.flatten_cons, ih]
  exact join _

theorem rationalRow_eq (A : Spec.Basis m n) (t : Fin m → ℚ) (i : Fin n) :
    rationalRow A t i =
      CenterRAM.rowWords (gsCoordinate A i t) (CenterBits.laterRow i (gsCoeff A i)) := by
  simp only [rationalRow, RationalChart.Exact.div_eq, RationalChart.Exact.dot_eq,
    RationalChart.Exact.gs_eq, RationalChart.Exact.lengthSq_eq]
  rfl

theorem reader_rows (q : Request d r m c) (hd : d = 0) :
    q.base.leaf.problem.rows = rationalRows q.A q.t q.hk := by
  have mat : q.base.leaf.problem.matrix = q.A := by
    change RationalChart.levelMatrix q.A q.M q.J = q.A
    rw [RationalChart.levelMatrix_eq, shear_identity hd, map_one, Matrix.mul_one]
  rw [ReverseRAM.Problem.rows, rationalRows_eq]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_))
  rw [ReverseRAM.Problem.row_eq, rationalRow_eq, mat]
  rfl

/-- The output information that can be shared even before selecting
any child list or sampling parameters. -/
structure Table (A : Spec.Basis m n) (t : Fin m → ℚ) (hk : c ≤ n) (F : ℕ) (v : Memory) : Prop where
  base : v 155 = (dst n F : ℤ)
  free : v 113 = (next n c F : ℤ)
  rows : WordsAt v (dst n F) (rationalRows A t hk)

theorem Output.table {q : Request d r m c} (out : Output q F v) (hd : d = 0) :
    Table q.A q.t q.hk F v := by
  refine ⟨out.base,out.free,?_⟩
  rw [← reader_rows q hd]
  exact out.rows

theorem Table.chart {batch : Batch} {b : Ports} {q : Request batch.d batch.r m c}
    {f : ℕ} (out : Table q.A q.t q.hk F v) (hd : batch.d = 0)
    (base : v 155 = b.rows) (room : next batch.n c F ≤ f) :
    Chart false batch b q f v := by
  have loc : b.rows = dst batch.n F := Int.ofNat_inj.mp (base.symm.trans out.base)
  change b.rows + c*(2+2*batch.n) ≤ f ∧ WordsAt v b.rows q.base.leaf.problem.rows ∧ _
  rw [loc, reader_rows q hd]
  exact ⟨room,out.rows,.inr (.inl hd)⟩

theorem Table.row (out : Table A t hk F v) (i : Fin c) :
    let l := i.castLE hk
    WordsAt v (dst n F + (c-(i.val+1))*rowLen n)
      (CenterRAM.rowWords (gsCoordinate A l t) (CenterBits.laterRow l (gsCoeff A l))) := by
  have len (a : Fin c) : (rationalRow A t (a.rev.castLE hk)).length = rowLen n :=
    CenterRAM.rowWords_length ..
  have rows := out.rows
  rw [rationalRows_eq] at rows
  have raw := (ShearRAM.words_rows (m := v) (a := dst n F)
    (fun a : Fin c => rationalRow A t (a.rev.castLE hk)) len).mp rows i.rev
  rw [Fin.rev_rev,Fin.val_rev,rationalRow_eq] at raw
  exact raw

/-- A proof index for the existing cache lemmas. No child, variance,
precision, key or tape is an input to the shared program. -/
def label (A : Spec.Basis m (15*0+r)) (t : Fin m → ℚ) (cut : c ≤ 15*0+r) (j : ℕ) :
    Request 0 r m c :=
  ⟨A,cut,t,RationalChart.Exact.zero,0,0,j+1,[fun _ => 0],Nat.zero_lt_succ 0,
    fun i => Fin.elim0 i⟩

section Auxiliary
variable {U : Spec.Basis m (15*0+r)} {cut : c ≤ 15*0+r}
    {D : ℤ} {X : GramCore.Data m (15*0+r)} {y : GramCore.Column m}
    {P : Program} {s : State}

theorem shared_runs (rep : Represents X y D U t) (full : LinearIndependent ℚ U.col)
    (h : Input (cache D X y) cut j src F u) :
    let n := 15*0+r
    let w := ShearRAM.levelBits (CacheLeaf.rowBits (cache D X y) cut) (j+1)
    Runs (window n c (j+1) F w) text u (ticks n c (j+1) w) (writes 0 r c (j+1) F)
      (fun v => Table U t cut F v ∧ Frame n c F u v ∧
        (Guest.Clean F u → Guest.Clean (next n c F) v)) := by
  apply (runs (q := label U t cut j) rfl rfl rep full h).result
  exact fun _ _ out => ⟨out.table rfl, out.frame, out.clean⟩

/-- A single placed path before choosing a compatible reader. Its time
bound uses the maximum bit width of the packed words themselves. -/
theorem shared_placed (rep : Represents X y D U t) (full : LinearIndependent ℚ U.col)
    (h : Input (cache D X y) cut j src F s.mem)
    (live : s.halted = false) (site : At P s.pc (image s.pc)) :
    let n := 15*0+r
    let C := cache D X y
    let B := CacheLeaf.rowBits C cut
    let T := polynomial n c (j+1) B F.size s.pc.size
    let S := spaceBudget n c (j+1) B F.size
    ∃ z k, Execution C (label U t cut j) src F P s z k ∧ Table U t cut F z.mem ∧
      run P k s = PMF.pure z ∧ z.pc = s.pc+221 ∧ z.halted = false ∧
      k ≤ fuel n c (j+1) (B+(j+1)+2) ∧ FlagImage.Local P s z T ∧
      ∀ i ≤ k, ∀ x ∈ (run P i s).support, During C (label U t cut j) src F s x T S := by
  intro n C B T S
  obtain ⟨z,k,e⟩ := placed (q := label U t cut j) rfl rfl rep full h live site
  obtain ⟨count,localRun,_,prefixes⟩ := e.polynomial_bound (bounded_iff.mpr le_rfl)
  exact ⟨z,k,e,e.result.table rfl,e.paid.returned,e.paid.pc,e.paid.live,count,localRun,prefixes⟩

end Auxiliary

#print axioms rationalRow
#print axioms rationalRows
#print axioms label
#print axioms rationalRow_eq
#print axioms reader_rows
#print axioms Table.chart
#print axioms Table.row
#print axioms shared_runs
#print axioms shared_placed

end CVPRelease.AuxRows
