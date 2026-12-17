import ExactCVP.ReleasePivotUseFetch

/-!
# Guards for both ends of the active square and for the diagonal
-/

namespace CVPRelease.PivotUse

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (addr Stored)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
local notation "widthOf" => LinftySVP.Algorithm.bits
local notation "Mem" => LinftySVP.Algorithm.Memory
open Edge (FitsTable TableAt)

namespace Read
variable {W : Window} {p n i a r j : ℕ} {s : Mem}

structure Tested (i a r j : ℕ) (u : Mem) : Prop where
  stop : u 81 = (i:ℤ)+a
  rowLo : u 82 = (r:ℤ)+1-i
  colLo : u 83 = (j:ℤ)+1-i
  rowHi : u 84 = (i:ℤ)+a-r
  colHi : u 85 = (i:ℤ)+a-j
  diff : u 86 = (j:ℤ)-i
  square : u 87 = ((r:ℤ)-j)*((r:ℤ)-j)

theorem signed {v : ℤ} (h : v.natAbs ≤ W.hi) :
    widthOf v ≤ (W.env 0).width := (Nat.size_le_size h).trans (address_word le_rfl (w := W))

theorem test_run (sp : Space W p n n) (ha : i+a ≤ n) (hr : r < n) (hj : j < n)
    (rank : s 50 = a) (cut : s 201 = i) (row : s 76 = r) (col : s 78 = j)
    (one : s 79 = 1) : Runs W (block tests) s 10 scratch (Tested i a r j) := by
  have reg := Grid.room sp
  have lim := sp.cols
  have iw := address_word (w := W) (i := i) (by omega)
  have aw := address_word (w := W) (i := a) (by omega)
  have rwid := address_word (w := W) (i := r) (by omega)
  have jw := address_word (w := W) (i := j) (by omega)
  have ow := address_word (w := W) (i := 1) (by omega)
  simp at iw aw rwid jw ow
  have uw : widthOf ((i:ℤ)+a) ≤ (W.env 0).width := signed (by omega)
  have rw' : widthOf ((r:ℤ)+1) ≤ (W.env 0).width := signed (by omega)
  have jw' : widthOf ((j:ℤ)+1) ≤ (W.env 0).width := signed (by omega)
  have dw : widthOf ((r:ℤ)-j) ≤ (W.env 0).width := signed (by omega)
  have safe : safeBlock W tests s := by
    simp [tests,safeBlock,safeOp,Named.Op.lower,bank,
      LinftySVP.Algorithm.Structured.Op.instruction,LinftySVP.Algorithm.Structured.Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,rank,cut,row,col,one]
    omega
  have wr : writesIn scratch tests s := by
    simp [tests,scratch,writesIn,Named.Op.lower,bank,LinftySVP.Algorithm.Structured.Op.writeAddress]
  apply Runs.block _ safe wr
  constructor <;> simp [tests,evalBlock,Named.Op.lower,bank,LinftySVP.Algorithm.Structured.Op.eval,Finsupp.update_apply,
    rank,cut,row,col,one]

theorem constant {E : Finset ℕ} (d : Fin 256) (hd : d.val ∈ E)
    {v : ℤ} (reg : ctl < W.hi) (hw : widthOf v ≤ (W.env 0).width) :
    Runs W (.atom (.const d v)) s 1 E (fun u => u d.val = v) := by
  apply Runs.atom
  · intro x; simp [Named.Op.lower]
  · have := d.isLt.trans reg
    simp [safeOp,Named.Op.lower,LinftySVP.Algorithm.Structured.Op.instruction,memoryAddresses,operands,hw,this]
  · simpa [Named.Op.lower,LinftySVP.Algorithm.Structured.Op.writeAddress] using hd
  · simp [Named.Op.lower,LinftySVP.Algorithm.Structured.Op.eval]

theorem diagonal_run (sp : Space W p n n) (hr : r < n) (hj : j < n)
    (test : s 87 = ((r:ℤ)-j)*((r:ℤ)-j)) :
    Runs W diagonal s 4 scratch (fun u => u 80 = if r = j then 1 else 0) := by
  have room := Grid.room sp
  have hw : widthOf (s 87) ≤ (W.env 0).width := by
    apply signed
    rw [test,Int.natAbs_mul]
    have h : ((r:ℤ)-j).natAbs ≤ n := by omega
    exact (Nat.mul_le_mul h h).trans ((Nat.le_add_left _ _).trans sp.stop)
  apply branch (t := 1) ⟨87,by decide⟩ hw room (by simp [scratch]) (by decide)
  · intro on
    have ne : r ≠ j := by
      intro e
      simp [test,e] at on
    simp only [ne,ite_false]
    exact constant 80 (by simp [scratch]) room (Nat.zero_le _)
  · intro off
    have eq : r = j := by
      by_contra h
      apply off
      rw [test,← pow_two]
      exact sq_pos_of_ne_zero (by omega)
    simp only [eq,ite_true]
    exact constant 80 (by simp [scratch]) room (address_word (i := 1) (by omega))

theorem column_run (sp : Space W p n n) (ha : i+a ≤ n) (hj : inside i a j)
    (h : Tested i a r j s) (col : s 78 = j) :
    Runs W column s 4 {ctl,88} (fun u => u 88 = ((if j = i then 0 else i+a-j : ℕ) : ℤ)) := by
  have room := Grid.room sp
  have lim := sp.cols
  unfold inside at hj
  have hw : widthOf (s 86) ≤ (W.env 0).width := signed (by rw [h.diff]; omega)
  apply branch (t := 1) ⟨86,by decide⟩ hw room (by simp) (by decide)
  · intro on
    have ne : j ≠ i := by rw [h.diff] at on; omega
    apply Runs.atom
    · intro x; simp [Named.Op.lower]
    · have uw : widthOf ((i:ℤ)+a) ≤ (W.env 0).width := signed (by omega)
      have jw := address_word (w := W) (i := j) (by omega)
      simp at jw
      simp [safeOp,Named.Op.lower,LinftySVP.Algorithm.Structured.Op.instruction,memoryAddresses,operands,h.stop,col]
      omega
    · simp [Named.Op.lower,LinftySVP.Algorithm.Structured.Op.writeAddress]
    · simp [Named.Op.lower,LinftySVP.Algorithm.Structured.Op.eval,h.stop,col,ne]
      omega
  · intro off
    have eq : j = i := by rw [h.diff] at off; omega
    simp only [eq,ite_true,Nat.cast_zero]
    exact constant 88 (by simp) room (Nat.zero_le _)

#print axioms test_run
#print axioms column_run
end Read
end CVPRelease.PivotUse
