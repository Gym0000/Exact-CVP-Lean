import ExactCVP.ReleaseProjectRows
import ExactCVP.ReleaseBatchSetup
import ExactCVP.ReleaseFlagGate

/-!
# An additive, input-uniform budget for the projection and encoding

The two programs allocate at actual frontiers. Large guest addresses
never enter the count of host operations.
-/
namespace CVPRelease.ProjectBatch
open LinftySVP.Algorithm (Program)
open FlagImage (Budget)
open FlagLayout (Bases)
open CVP.Parameters (HasRate Cost)
open LinkRate (length_rate rank_rate const_rate scale_rate mul_zero_rate)
open GramRebase (cacheWidth stageWidth)

def program (pc : ℕ) := ProjectRows.program pc ++ BatchSetup.program (pc+132)

theorem length (pc : ℕ) : (program pc).length = 315 := by
  rw [program,List.length_append,ProjectRows.length,BatchSetup.length]

def operand (L : ℕ) := cacheWidth L + cacheWidth L + 1

def projection (n L : ℕ) := 2*(n*L+n)

def extra (n L : ℕ) := projection n L + BatchSetup.spacePoly L n n (operand L)

def fee (ceiling : Cost) (n L : ℕ) :=
  let h := ceiling n L
  let w := operand L
  6800 * (L+n+stageWidth L+h+300+9)^7 +
    (BatchSetup.tickPoly L n w + BatchSetup.timePoly (h+projection n L) 432 L n n w)

theorem operand_rate : HasRate (fun _ L => operand L) 0 :=
  (GramRebase.cache_rate.add GramRebase.cache_rate).add (const_rate 1)

theorem projection_rate : HasRate projection 0 :=
  scale_rate 2 ((mul_zero_rate rank_rate length_rate).add rank_rate)

theorem word_rate :
    HasRate (fun n L => QueryRAM.wordPoly L n (operand L)) 0 :=
  (((scale_rate 2 operand_rate).add rank_rate).add length_rate).add (const_rate 1)

theorem pair_rate : HasRate (fun n L => QueryRAM.count L n) 0 :=
  (const_rate 2).add (scale_rate 2 (mul_zero_rate length_rate rank_rate))

theorem space_rate : HasRate (fun n L => BatchSetup.spacePoly L n n (operand L)) 0 := by
  have reps := rank_rate.add (const_rate 3)
  have wire := (mul_zero_rate ((scale_rate 2 word_rate).add (const_rate 2)) pair_rate).add
    (const_rate 1)
  have cap := mul_zero_rate wire wire
  have prod := mul_zero_rate (rank_rate.add reps) rank_rate
  have first := (((length_rate.add rank_rate).add reps).add prod).add pair_rate
  exact ((((first.add wire).add (const_rate 2)).add cap).add cap).add rank_rate

theorem extra_rate : HasRate extra 0 := projection_rate.add space_rate

theorem tick_rate : HasRate (fun n L => BatchSetup.tickPoly L n (operand L)) 0 := by
  have cells := mul_zero_rate length_rate rank_rate
  have cell := ((const_rate 43).add (scale_rate 11 rank_rate)).add (scale_rate 12 word_rate)
  have tick := (const_rate 9).add (mul_zero_rate cells cell)
  have term := (const_rate 26).add (scale_rate 15 word_rate)
  have wire := (tick.add (const_rate 16)).add (mul_zero_rate pair_rate term)
  have unit := (const_rate 5).add ((mul_zero_rate (mul_zero_rate rank_rate rank_rate)
    (const_rate 10)).add (const_rate 3))
  exact ((((const_rate 7).add unit).add (const_rate 9)).add (wire.add (const_rate 12))).add
    (const_rate 13)

theorem fee_rate {ceiling : Cost} (h : HasRate ceiling 0) : HasRate (fee ceiling) 0 := by
  have setup := scale_rate 6800 (SvcRate.pow_rate (((((length_rate.add rank_rate).add
    GramRebase.stage_rate).add h).add (const_rate 300)).add (const_rate 9)) 7)
  have addr := (((h.add projection_rate).add (const_rate 432)).add space_rate).add (const_rate 185)
  have word := word_rate
  have tick := tick_rate
  have width := (word.add addr).add (const_rate 2)
  have price := ((const_rate 1).add (scale_rate 3 addr)).add (SvcRate.pow_rate
    (width.add (const_rate 1)) 2)
  exact setup.add (tick.add (mul_zero_rate price tick))

variable {a : Bases} {m n i L l b free pc : ℕ} {ceiling : Cost}

theorem project_span (hm : m ≤ L) (hi : i ≤ n) :
    ProjectRows.frontier a m n i ≤ a.free + projection n L := by
  rw [ProjectRows.frontier,ProjectRows.q_eq _ _ hi,ProjectRows.words,projection]
  have h := Nat.mul_le_mul_left n hm
  have le := Nat.mul_le_mul_right m (Nat.sub_le n i)
  omega

theorem batch_space (hm : m ≤ L) (hr : i ≤ n) (hb : b ≤ operand L) :
    BatchSetup.spacePoly m i n b ≤ BatchSetup.spacePoly L n n (operand L) := by
  simp only [BatchSetup.spacePoly,Issued.lengthPoly,QueryRAM.wordPoly,QueryRAM.count]
  gcongr

theorem batch_time (hm : m ≤ L) (hr : i ≤ n) (hb : b ≤ operand L)
    (hf : free.size ≤ ceiling n L + projection n L) (hi : pc.size ≤ 432) :
    BatchSetup.tickPoly m i b + BatchSetup.timePoly free.size pc.size m i n b ≤
    BatchSetup.tickPoly L n (operand L) + BatchSetup.timePoly (ceiling n L+projection n L)
      432 L n n (operand L) := by
  have space := batch_space hm hr hb
  simp only [BatchSetup.timePoly,BatchSetup.tickPoly,BatchSetup.widthPoly,BatchSetup.addressPoly,
    QueryRAM.wirePoly,QueryRAM.tickPoly,QueryRAM.wordPoly]
  gcongr

#print axioms program
#print axioms extra_rate
#print axioms fee_rate
end CVPRelease.ProjectBatch
