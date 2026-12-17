import ExactCVP.ReleaseMulSetup
import ExactCVP.ReleaseFlagMul
import ExactCVP.ReleasePivotTransition

/-! # The two physical matrix multiplications of a greedy column update -/
namespace CVPRelease.MulPhase
open FlagBank (Before Reserved Current)
open FlagLayout (Bases Header Layout)
open FlagImage (Local)
open GramCore (Data Column)
open Tiny (Change)
open LinftySVP.Algorithm (Memory State Program WellFormed)
open CVP.Parameters (Schedule Cost HasRate)
open LinkRate (rank_rate length_rate scale_rate const_rate mul_zero_rate)

variable {m n L i w d p : ℕ} {H : Program} {s z : State} {a : Bases}
    {X : Data m n} {y : Column m} {U V : Change n} {D : ℤ} {c : Schedule}

def next (d m n : ℕ) : Bases := ⟨d, FlagMul.square d m n,FlagMul.frontier d m n⟩

def growth (m n : ℕ) := (n+1)*m + n*n

def program (second : Bool) (pc : ℕ) :=
  MulSetup.program second pc ++ FlagMul.program (pc+MulSetup.ticks second)

theorem length (second : Bool) (pc : ℕ) :
    (program second pc).length = MulSetup.ticks second+120 := by
  rw [program,List.length_append,MulSetup.length,FlagMul.program_length]

theorem end_eq : (next d m n).free = d+growth m n := by
  simp only [next,FlagMul.frontier,FlagMul.square,growth,Nat.add_assoc]

theorem layout (h : Layout L m n a) (le : a.free ≤ d) : Layout L m n (next d m n) := by
  have lo := h.colsHigh
  have src := h.consumed
  have mid := h.matrix
  have dst := h.transformation
  constructor <;> simp only [next,FlagMul.frontier,FlagMul.square,Nat.succ_mul] <;> omega

/-- Values returned by either product before the high bank is committed. -/
structure Output (c : Schedule) (L : ℕ) (D : ℤ) (a : Bases) (i d : ℕ)
    (X : Data m n) (y : Column m) (U : Change n) (s z : State) : Prop where
  well : WellFormed z
  below : Before d s.mem z.mem
  live : z.halted = false
  keep : Header c L m n D a i z.mem
  layout : Layout L m n (next d m n)
  xBase : z.mem 215 = (d:ℤ)
  uBase : z.mem 216 = ((next d m n).change:ℤ)
  free : z.mem 217 = ((next d m n).free:ℤ)
  cols : GramRAM.Packed z.mem d X y
  change : Edge.TableAt z.mem (next d m n).change U
  clean : Guest.Clean (next d m n).free z.mem

def stageCost (m n w a pc : ℕ) :=
  (ScheduleRAM.budget 9 (m+n+a)).time + FlagMul.cost m n w w w a (pc+9)

theorem rate {w a : Cost} (hw : HasRate w 0) (ha : HasRate a 0) (pc : ℕ) :
    HasRate (fun n L => stageCost L n (w n L) (a n L) pc) 0 := by
  have d := (((length_rate.add rank_rate).add ha).add (const_rate 12))
  have pre := mul_zero_rate ((const_rate 28).add (VoteRate.power_rate d 2)) (const_rate 9)
  have addr := (ha.add (const_rate (pc+9))).add (const_rate 2)
  have word := ((((hw.add hw).add hw).add rank_rate).add addr).add (const_rate 3)
  have price := ((const_rate 1).add (scale_rate 3 addr)).add (SvcRate.pow_rate word 2)
  have loop := mul_zero_rate (mul_zero_rate rank_rate (length_rate.add rank_rate))
    ((scale_rate 14 rank_rate).add (const_rate 13))
  have count := ((loop.add (scale_rate 12 length_rate)).add (scale_rate 18 rank_rate)).add
    (const_rate 44)
  exact pre.add (mul_zero_rate price count)

theorem uniform {M B I : ℕ} (hm : m ≤ M) (hd : d.size ≤ B) (hp : p ≤ I)
    (second : Bool) :
    (ScheduleRAM.budget (MulSetup.ticks second) (MulSetup.width m n d)).time +
      FlagMul.cost m n w w w d.size (p+MulSetup.ticks second).size ≤ stageCost M n w B I := by
  have lo : MulSetup.ticks second ≤ 9 := by cases second <;> decide
  have a := (Nat.size_le.mpr Nat.lt_two_pow_self : m.size ≤ m).trans hm
  have r : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have k : (p+MulSetup.ticks second).size ≤ I+9 :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.add_le_add hp lo)
  simp only [stageCost,ScheduleRAM.budget,MulSetup.width,FlagMul.cost,FlagMul.price,Nat.pow_eq]
  gcongr

theorem apply_factor (h : Current c L D a i X y U s.mem) (second : Bool)
    (right : if second then d=p+n*n+n else s.mem 202=(p:ℤ))
    (ptr : s.mem 239 = (d:ℤ)) (low : a.free ≤ p) (endAt : p+n*n ≤ d)
    (data : Edge.TableAt s.mem p V) (clean : Guest.Clean d s.mem)
    (hx : GramRAM.Small w X y) (hu : Edge.FitsTable w U) (hv : Edge.FitsTable w V)
    (live : s.halted = false) (wf : WellFormed s) (here : Guest.Placed H s.pc (program second s.pc)) :
    ∃ z, Local H s z ((ScheduleRAM.budget (MulSetup.ticks second)
      (MulSetup.width m n d)).time + FlagMul.cost m n w w w d.size
      (s.pc+MulSetup.ticks second).size) ∧
      z.pc = s.pc + (MulSetup.ticks second + 120) ∧
      Output c L D a i d (GramRebase.multiply X V) y (U*V) s z := by
  unfold program at here
  obtain ⟨u,move,args⟩ := MulSetup.adapter h.bank h.lay second right ptr low endAt live
    (Compile.placed_left here)
  have pl := Compile.placed_right here
  rw [MulSetup.length,← move.next] at pl
  have save : Reserved s.mem u.mem := fun j l r => move.frame _ (by rw [MulSetup.mem_writes];omega)
  have high : Before d s.mem u.mem := fun j l _ => move.frame _ (by rw [MulSetup.mem_writes];omega)
  have after : Guest.Clean d u.mem := by
    have := h.lay.changeHigh
    have := h.lay.transformation
    exact fun j hj => (move.frame _ (by rw [MulSetup.mem_writes];omega)).trans (clean _ hj)
  have left := h.lay.matrix
  have last := h.lay.transformation
  have above := h.lay.changeHigh
  have more : a.free ≤ d := by omega
  have state := h.keep save (fun j lo hi => high _ lo (hi.trans_le more))
  have rightAt := FlagBank.table data (by omega) endAt high
  have lay : FlagMul.Layout a.cols a.change p d m n :=
    ⟨h.lay.colsHigh,above,by omega,by rw [FlagMul.square_eq];omega,by omega,endAt⟩
  have init : FlagMul.Input a.cols a.change p d X y U V u.mem :=
    ⟨⟨args.rows,args.cols,args.base,args.right,args.target,state.vectors,rightAt⟩,args.left,state.coeff⟩
  obtain ⟨z,k,path,pc,alive,ticks,cost,_,_,_,kept,cols,change,uBase,free,_,_,fresh,prev,_,tail,_⟩ :=
    FlagMul.physical lay init hx hu hv move.live pl
  have first : Local H s u (ScheduleRAM.budget (MulSetup.ticks second)
      (MulSetup.width m n d)).time :=
    ⟨⟨_,Nat.le_mul_of_pos_left _ (by omega),move.run_eq⟩,move.paid,move.live⟩
  have secondRun : Local H u z (FlagMul.cost m n w w w d.size
      (s.pc+MulSetup.ticks second).size) := by
    rw [move.next] at cost
    exact ⟨⟨k,ticks.trans (Nat.le_mul_of_pos_left _ (by dsimp only [FlagMul.price]; positivity)),path⟩,cost,alive⟩
  have run := first.join secondRun
  exact ⟨z,run,by rw [pc,move.next,Nat.add_assoc],run.well wf,
    fun j l r => (prev j (by omega) r).trans (high _ l r),alive,FlagBank.header state.bank fresh,
    layout h.lay more,kept.dst,uBase,free,cols,change,tail after⟩

#print axioms program
#print axioms apply_factor
#print axioms rate
end CVPRelease.MulPhase
