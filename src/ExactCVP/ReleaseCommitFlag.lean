import ExactCVP.ReleaseMulPhase

/-! # Updating the three live pointers and both loop counters after a size pass -/
namespace CVPRelease.CommitFlag
open LinftySVP.Algorithm (Memory State Program WellFormed addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVPRelease.ScheduleRAM
open FlagLayout (Bases Header)
open FlagBank (Before Current)
open CVP.Parameters (Schedule)
open GramCore (Data Column)
open Tiny (Change)

variable {m n i L d : ℕ} {c : Schedule} {D : ℤ} {a r : Bases}
    {H : Program} {s v : State} {t : Memory} {X : Data m n} {y : Column m} {U : Change n}

def ops : Ops :=
  [.const ⟨20,by decide⟩ 0,
   .add ⟨244,by decide⟩ ⟨215,by decide⟩ ⟨20,by decide⟩,
   .add ⟨245,by decide⟩ ⟨216,by decide⟩ ⟨20,by decide⟩,
   .add ⟨246,by decide⟩ ⟨217,by decide⟩ ⟨20,by decide⟩,
   .add ⟨247,by decide⟩ ⟨247,by decide⟩ ⟨254,by decide⟩,
   .sub ⟨248,by decide⟩ ⟨248,by decide⟩ ⟨254,by decide⟩]

def program (pc : ℕ) := code (block ops) pc
def writes := insert 20 (rg 244 5)

theorem length (pc : ℕ) : (program pc).length = 6 := rfl

theorem mem {j : ℕ} : j ∈ writes ↔ j = 20 ∨ (244 ≤ j ∧ j < 249) := by simp [writes,mem_rg]

theorem exact (bank : Header c L m n D a i s.mem) (hi : i < n)
    (x : s.mem 215 = (r.cols:ℤ)) (ch : s.mem 216 = (r.change:ℤ)) (endAt : s.mem 217 = (r.free:ℤ))
    (lay : FlagLayout.Layout L m n r) (live : s.halted = false)
    (here : Guest.Placed H s.pc (program s.pc)) :
    ∃ u, Return H ops (n.size+r.free.size) 6 writes s u ∧ Header c L m n D r (i+1) u.mem := by
  let W := window (n.size+r.free.size)
  have lim := lay.transformation
  have packed := lay.matrix
  have b₀ := Nat.size_le_size (show r.cols ≤ r.free by omega)
  have b₁ := Nat.size_le_size (show r.change ≤ r.free by omega)
  have b₂ := Nat.size_le_size hi.le
  have b₃ := Nat.size_le_size (Nat.sub_le n i)
  have bcols : addressBits r.cols ≤ (W.env 0).width := wide (b₀.trans (Nat.le_add_left ..))
  have bchange : addressBits r.change ≤ (W.env 0).width := wide (b₁.trans (Nat.le_add_left ..))
  have bfree : addressBits r.free ≤ (W.env 0).width := wide (Nat.le_add_left ..)
  have bindex : addressBits i ≤ (W.env 0).width := wide (b₂.trans (Nat.le_add_right ..))
  have bleft : addressBits (n-i) ≤ (W.env 0).width := wide (b₃.trans (Nat.le_add_right ..))
  have safe : safeBlock W ops s.mem := by
    simp [ops,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,x,ch,endAt,bank.index,bank.left,bank.one,
      bcols,bchange,bfree,bindex,bleft]
    simp [W,window,Window.env]
  have ok : writesIn writes ops s.mem := by
    simp [writesIn,ops,writes,Named.Op.lower,writeAddress,mem_rg]
  have cert : Checked (n.size+r.free.size) ops s.mem (evalBlock ops s.mem) writes :=
    ⟨safe,ok,rfl⟩
  obtain ⟨u,mv,res⟩ := cert.placed (n:=6) rfl rfl (by decide) rfl live here
  refine ⟨u,mv,⟨(mv.frame 240 (by decide)).trans bank.rank,
    (mv.frame 241 (by decide)).trans bank.rows,(mv.frame 242 (by decide)).trans bank.length,
    (mv.frame 243 (by decide)).trans bank.den,?_,?_,?_,?_,?_,
    (mv.frame 249 (by decide)).trans bank.main,(mv.frame 250 (by decide)).trans bank.source,
    (mv.frame 251 (by decide)).trans bank.divisor,(mv.frame 252 (by decide)).trans bank.saving,
    (mv.frame 253 (by decide)).trans bank.width,(mv.frame 254 (by decide)).trans bank.one,
    (mv.frame 255 (by decide)).trans bank.zero⟩⟩
  all_goals simp [res,ops,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,
    x,ch,endAt,bank.index,bank.left,bank.one]
  omega

theorem commit (out : MulPhase.Output c L D a i d X y U s v) (hi : i < n)
    (here : Guest.Placed H v.pc (program v.pc)) :
    let b := MulPhase.next d m n
    ∃ u, FlagImage.Local H v u (budget 6 (n.size+b.free.size)).time ∧
      u.pc = v.pc+6 ∧ Current c L D b (i+1) X y U u.mem ∧ Guest.Clean b.free u.mem ∧
      Before d s.mem u.mem := by
  intro b
  obtain ⟨u,mv,ready⟩ := exact (r:=b) out.keep hi out.xBase out.uBase out.free out.layout out.live here
  have high (j : ℕ) (lo : 258 ≤ j) : u.mem j = v.mem j := mv.frame _ (by rw [mem];omega)
  have top : 258 ≤ b.free := out.layout.changeHigh.trans
    ((Nat.le_add_right ..).trans out.layout.transformation)
  have before : Before b.free v.mem u.mem := fun j lo _ => high j lo
  have low : d ≤ b.free := by unfold b; rw [MulPhase.end_eq]; omega
  have lay : FlagLayout.Layout L m n b := out.layout
  exact ⟨u,⟨⟨6,Nat.le_mul_of_pos_left _ (by omega),mv.run_eq⟩,mv.paid,mv.live⟩,mv.next,
    ⟨lay,ready,FlagBank.packed (p:=b.cols) out.cols lay.colsHigh
      (lay.matrix.trans ((Nat.le_add_right ..).trans lay.transformation)) before,
      FlagBank.table out.change lay.changeHigh lay.transformation before⟩,
    fun j hj => (high j (top.trans hj)).trans (out.clean j hj),out.below.seq before low⟩

#print axioms program
#print axioms commit
end CVPRelease.CommitFlag
