import ExactCVP.ReleaseNextTurnOrder

/-! # Physical composition with the chronological table materializer -/

namespace CVPRelease.NextTurn

open LinftySVP.Algorithm (Memory Program State bits addressBits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open scoped RSA.Machine.Primitives
open TurnTable (Request)
open Edge (Log)
open GridRAM (PairAt)
open FlagImage (Local)
open TurnTable (requests encode pair read readAt interpret count fallback trial)
open GridRAM (pack)

variable {m v : Memory} {X Y N f d F n L k : ℕ} {xs ys : List Grid.Width}
  {rs skip rest : List Request} {P : Program} {s t : State} {e : Exits}

/-- Positivity and a clean frontier already imply that every actual
source word is below it. There is no separation requirement between tables. -/
theorem Rows.resident (rows : Rows m X xs) (clean : Guest.Clean f m) (T : ℕ) :
    TurnTable.Resident m f T X xs := by
  refine ⟨rows.data,Finset.disjoint_left.mpr ?_⟩
  intro i wr mem
  rw [TurnTable.mem_writes] at wr
  rw [mem_rg] at mem
  have small : 0 < xs.length := by omega
  have first := (rows 0 small).high
  have last := (rows (xs.length-1) (by omega)).below clean
  omega

theorem materialized (out : TurnTable.Result X xs.length Y ys.length N f v)
    (fr : SameOutside (TurnTable.writes f (count xs.length ys.length N)) m v)
    (cold : Rows m X xs) (hot : Rows m Y ys) (ports : Ports m f n L) :
    Table v X xs Y ys N f (requests X xs.length Y ys.length N) ∧
    Ports v (f+3*count xs.length ys.length N) n L := by
  have hf := ports.high
  have keep {Z : ℕ} {ws : List Grid.Width} (rows : Rows m Z ws) : Rows v Z ws := by
    have data := (GridRAM.pack_iff ws).mp ((rows.resident ports.clean _).keep fr)
    exact fun i hi => ⟨(rows i hi).high,data i hi,(rows i hi).pos⟩
  refine ⟨of_result out hf (keep cold) (keep hot),out.next,?_,?_,by omega,?_⟩
  · exact (fr 240 (by rw [TurnTable.mem_writes]; omega)).trans ports.rank
  · exact (fr 122 (by rw [TurnTable.mem_writes]; omega)).trans ports.tags
  · intro i hi
    exact (fr i (by rw [TurnTable.mem_writes]; omega)).trans (ports.clean i (by omega))

/-- The two programs are adjacent. The join uses the actual 57-word
return address, with no transfer or header initialization in between. -/
def linked (pc : ℕ) (e : Exits) : Program := TurnTable.code pc ++ code (pc+57) e

theorem linked_length (pc : ℕ) (e : Exits) : (linked pc e).length = 90 := by
  rw [linked,List.length_append,TurnTable.code_length,code_length]

theorem linked_placed (pre post : Program) (e : Exits) :
    At (pre ++ linked pre.length e ++ post) pre.length (linked pre.length e) := by
  intro i hi
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]

/-- Paid execution through the actual handoff. The first state of the
dispatcher is the last state of the producer, including time and peak. -/
theorem start (args : TurnTable.Inputs X xs.length Y ys.length N s.mem)
    (cold : Rows s.mem X xs) (hot : Rows s.mem Y ys) (ports : Ports s.mem f n L)
    (live : s.halted = false) (here : At P s.pc (linked s.pc e)) :
    let rs := requests X xs.length Y ys.length N
    let T := count xs.length ys.length N
    let K := TurnTable.ticks xs.length ys.length N
    let b := TurnTable.timeBudget T (TurnTable.inputBits X xs.length Y ys.length N f) s.pc.size
    ∃ v, TurnTable.Placed P s v X xs.length Y ys.length N f ∧
      Runs (TurnTable.window X xs.length Y ys.length N f) TurnTable.text s.mem K
        (TurnTable.writes f T) (TurnTable.Result X xs.length Y ys.length N f) ∧
      Table v.mem X xs Y ys N f rs ∧ Ports v.mem (f+3*T) n L ∧
      (∀ (skip rest : List Request), rs = skip ++ rest →
        let w := atSuffix v.mem f skip rest
        Input w (f+3*skip.length) rest.length (current w rest) ∧
          (current w rest).wire = rest.head? ∧ read w = rest) ∧
      ∃ t, let a := current v.mem rs
           Result P e v t f T a ∧ Local P v t (a.fee v.pc e f T) ∧
           run P (K+a.ticks) s = PMF.pure t ∧
           t.time ≤ s.time + (b + a.fee v.pc e f T) ∧
           Table t.mem X xs Y ys N (f+a.advance) rs.tail ∧
           Ports t.mem (nextFront (f+3*T) a) n L := by
  intro rs T K b
  obtain ⟨v,p,_,_⟩ := TurnTable.placed_run ports.high args ports.free live here.left
  obtain ⟨tab,hp⟩ := materialized p.out p.path.frame cold hot ports
  have site := here.right
  rw [TurnTable.code_length,← p.pc] at site
  obtain ⟨t,path,_,_,after,_,hp',_⟩ := tab.dispatch hp p.live site
  have len : rs.length = T := TurnTable.requests_length ..
  change Result P e v t f rs.length (current v.mem rs) at path
  rw [len] at path
  refine ⟨v,p,p.path.runs p.out,tab,hp,?_,t,path,path.localRun,
    by rw [p.resume,path.law],path.localRun.time.trans
      ((Nat.add_le_add_right p.time _).trans_eq (Nat.add_assoc ..)),after,hp'⟩
  intro skip rest eq w
  have suf := tab.atSuffix eq
  have input := suf.input (hp.atSuffix f skip rest)
  exact ⟨input.1,input.2,suf.read_eq⟩

#print axioms linked
#print axioms Rows.resident
#print axioms materialized
#print axioms start

end CVPRelease.NextTurn
