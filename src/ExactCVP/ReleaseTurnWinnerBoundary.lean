import ExactCVP.ReleaseTurnWinnerTests

/-! # Zero dimensions, coincident addresses and the exclusive endpoint -/
namespace CVPRelease.TurnWinner.Test

open LinftySVP.Algorithm (Memory Program State init init_wellFormed bits run run_add)
open LinftySVP.Algorithm.Structured (At)
open RSA.RAM.Lib.Compose (Runs)
open Spec (Basis Coeff)
open ScoreFold (Row)
open CVPBase.Distance (squared key)

variable {m n F p q w : ℕ} {s : Memory}

theorem no_rows {B : Basis 0 n} {t : Fin 0 → ℚ} {x z : Row n}
    (arg : Args F w p q B t z s) (inc : Incumbent F w B t (some x) s) :
    Runs (window F w (bits (s 220)) 0 n) text s 29 writes (fun a =>
      a 169 = s 169 ∧ a 170 = s 170 ∧ a 171 = s 171 ∧ a 212 = (F : ℤ) ∧ a 220 = s 220) := by
  obtain ⟨_,tr,out⟩ := path arg inc le_rfl
  have le : squared B t x.2 ≤ squared B t z.2 := by simp [squared]
  obtain ⟨_,tag,ptr,val⟩ := out.retain inc le
  rw [ticks_present,Nat.zero_mul,Nat.zero_add] at tr
  exact tr.runs ⟨tag,ptr,val,out.frontier,out.restore⟩

theorem no_columns {B : Basis m 0} {t : Fin m → ℚ} {x z : Row 0}
    (arg : Args F w p q B t z s) (inc : Incumbent F w B t (some x) s) :
    Runs (window F w (bits (s 220)) m 0) text s (m*17+29) writes (fun a =>
      a 169 = s 169 ∧ a 170 = s 170 ∧ a 171 = s 171 ∧ a 212 = (F : ℤ) ∧ a 220 = s 220) := by
  obtain ⟨_,tr,out⟩ := path arg inc le_rfl
  have eq : x.2 = z.2 := Subsingleton.elim ..
  obtain ⟨_,tag,ptr,val⟩ := out.retain inc (by rw [eq])
  rw [ticks_present] at tr
  exact tr.runs ⟨tag,ptr,val,out.frontier,out.restore⟩

/-- For an empty row the winning address and the destination may coincide.
All four read-only arrays start and finish at 265, whose contents stay arbitrary. -/
noncomputable def endpoint (s : Memory) : Memory :=
  let a := (((s.update 165 0).update 166 0).update 167 265).update 168 265
  let b := (a.update 217 265).update 225 265
  ((b.update 240 0).update 242 11).update 245 265

theorem endpoint_args (s : Memory) :
    Args 265 0 265 265 (0 : Basis 0 0) 0 (265,0) (endpoint s) := by
  refine ⟨⟨by decide,by decide,by decide,by decide,?_,?_,?_,?_,
    fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,
    ?_,⟨by decide,by decide,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,?_⟩ <;>
    simp [endpoint,Finsupp.update_apply]

theorem endpoint_change (s : Memory) :
    ChangeAt 11 265 265 (0 : Tiny.Change 0) (endpoint s) := by
  refine ⟨by decide,by decide,?_,?_,?_,fun i => Fin.elim0 i⟩ <;>
    simp [endpoint,Finsupp.update_apply]

theorem shared_endpoint (s : Memory) (before after : Program) :
    let a := {init (endpoint s) with pc := before.length}
    let host := before ++ singleCode before.length ++ after
    ∃ b, run host 35 a = PMF.pure b ∧ b.pc = before.length + 68 ∧
      b.mem 169 = 1 ∧ b.mem 170 = 265 ∧ b.mem 171 = 0 ∧ b.mem 202 = 265 ∧
      b.mem 204 = 265 ∧ b.mem 212 = 265 ∧ b.mem 220 = s 220 ∧ b.mem 257 = s 257 ∧
      b.mem 265 = s 265 ∧ SearchFork.Output 11 9 (0 : Tiny.Change 0) 0 b := by
  intro a host
  have here : At host a.pc (singleCode a.pc) := placement before after singleCode
  have well : LinftySVP.Algorithm.WellFormed a := init_wellFormed _
  obtain ⟨b,eq,pc,_,out,_,result⟩ :=
    single (endpoint_args s) (endpoint_change s) well rfl here
  refine ⟨b,eq,pc,out.cache.tag,out.cache.ptr,out.cache.val.trans ?_,out.source,out.dest,out.clean,
    out.saved.trans ?_,(out.high 257 (by decide)).trans ?_,(out.high 265 (by decide)).trans ?_,result⟩
  · change key (0 : Basis 0 0) 0 0 = 0
    rw [← ScoreRAM.score_key]
    simp [ScoreRAM.score]
  all_goals simp [a,init,FasterSVP.RAM.init,endpoint,Finsupp.update_apply]

/-- Overlapping the old and new row, including a repeated pointer,
never changes the stored triple. -/
theorem same_pointer {B : Basis m n} {t : Fin m → ℚ} {x z : Row n}
    (arg : Args F w p q B t z s) (inc : Incumbent F w B t (some x) s)
    (equal : s 170 = s 217) :
    Runs (window F w (bits (s 220)) m n) text s (m*(10*n+17)+29) writes (fun a =>
      a 169 = s 169 ∧ a 170 = s 170 ∧ a 171 = s 171 ∧ a 214 = s 217 ∧ a 220 = s 220) := by
  have ptr : (x.1 : ℤ) = (z.1 : ℤ) := inc.ptr.symm.trans (equal.trans arg.ptr)
  have addr := Int.ofNat_inj.mp ptr
  have data : x.2 = z.2 := by
    funext i
    rw [← (inc.row _ rfl).data i,addr,arg.row.data i]
  obtain ⟨_,tr,out⟩ := path arg inc le_rfl
  obtain ⟨_,tag,r,k⟩ := out.retain inc (by rw [data])
  rw [ticks_present] at tr
  exact tr.runs ⟨tag,r,k,out.incoming,out.restore⟩

/-- Run two adjacent copies in the same program. The first can take any
comparison branch. The second consumes the returned pointer, wins no tie,
and restores the same signed word without any intervening setup. -/
theorem back_to_back {B : Basis m n} {t : Fin m → ℚ} {old : ScoreFold.Reply n}
    {z : Row n} {a : State} {P : Program}
    (arg : Args F w p q B t z a.mem) (inc : Incumbent F w B t old a.mem)
    (live : a.halted = false) (here : At P a.pc (code a.pc ++ code (a.pc+63))) :
    ∃ b c, run P (ticks m old z) a = PMF.pure b ∧
      run P (ticks m old z + (m*(10*n+17)+29)) a = PMF.pure c ∧
      c.pc = a.pc+126 ∧ c.halted = false ∧
      c.mem 169 = b.mem 169 ∧ c.mem 170 = b.mem 170 ∧ c.mem 171 = b.mem 171 ∧
      c.mem 212 = (F : ℤ) ∧ c.mem 220 = a.mem 220 ∧
      read n c.mem = ScoreFold.advance B t old (some z) ∧
      FlagImage.Local P a c (2 * fee F (a.pc+126) w (bits (a.mem 220)) m n) := by
  obtain ⟨b,first,mv,out⟩ := placed arg inc le_rfl live here.left
    (show a.pc+63 ≤ a.pc+126 by omega)
  obtain ⟨x,eq,args₂,inc₂⟩ := out.revisit
  have secondSite : At P b.pc (code b.pc) := by
    rw [first.next]
    have site := here.right
    rw [code_length] at site
    exact site
  obtain ⟨c,second,again,done⟩ := placed args₂ inc₂ out.saved_width.2.le mv.live secondSite
    (show b.pc+63 ≤ a.pc+126 by rw [first.next])
  obtain ⟨win,tag,ptr,val⟩ := done.retain inc₂ le_rfl
  rw [ticks_present] at second
  refine ⟨b,c,first.run_eq,?_,by rw [second.next,first.next],again.live,tag,ptr,val,
    done.frontier,done.restore.trans out.restore,win.read_eq.trans eq.symm,?_⟩
  · rw [run_add,first.run_eq,PMF.pure_bind,second.run_eq]
  · rw [two_mul]
    exact mv.join again

#print axioms no_rows
#print axioms no_columns
#print axioms endpoint_args
#print axioms endpoint_change
#print axioms shared_endpoint
#print axioms same_pointer
#print axioms back_to_back

end CVPRelease.TurnWinner.Test
