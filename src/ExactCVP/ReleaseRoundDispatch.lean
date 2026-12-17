import ExactCVP.ReleaseRoundMemory

/-! # Bounding the current dispatch by the original stored widths and arena ceiling -/
namespace CVPRelease.RoundImage
open LinftySVP.Algorithm (Program State Memory)
open NextTurn (Action Result current resolve)
open TurnTable (Request)
open Spec (Coeff)
open FlagImage (Local Stage)
open DenomRAM (addrLen_eq)
variable {m n : ℕ}

def operand (r : Core m n) (b : Branches) (pc : ℕ) :=
  (head pc).size + (send b pc).size + (cold pc).size + (hot b pc).size +
    (score b pc).size + 4*r.top.size + 5*r.width + n.size

def inspect (r : Core m n) (b : Branches) (pc : ℕ) := NextTurn.budget (operand r b pc) 21

variable {r : Core m n} {b : Branches} {s z v : State} {P : Program}
    {a : Action} {pc d F i : ℕ} {rs : List Request} {item : Request} {x : Option (Coeff n)}

theorem charged {j k B W : ℕ} (h : B ≤ W) (n : j ≤ k) :
    NextTurn.budget B j ≤ NextTurn.budget W k := by
  rw [NextTurn.budget,NextTurn.budget,NextTurn.rate,NextTurn.rate,Nat.pow_eq,Nat.pow_eq]
  gcongr

theorem cost (e : Base r) (h : Loop r pc rs x s d F) (b : Branches) :
    (current s.mem rs).fee s.pc (exits b pc) d rs.length ≤ inspect r b pc := by
  rw [Action.fee,inspect,h.site]
  refine charged ?_ (by cases current s.mem rs <;> simp [Action.ticks])
  have low := h.low
  have endAt := h.endAt
  have large : F ≤ r.top := Nat.le_of_add_right_le h.room
  have dsmall := Nat.size_le_size (show d ≤ r.top by omega)
  have small := Nat.size_le_size (show rs.length ≤ r.top by omega)
  have fsmall := Nat.size_le_size large
  have tag := e.level
  have cast (v : ℕ) : DenomRAM.addrLen v = v.size := addrLen_eq v
  cases rs with
  | nil =>
    simp only [current,Action.width,NextTurn.doneBits,exits,cast,operand]
    omega
  | cons req rs =>
    rw [List.length_cons] at small ⊢
    have port := h.ports e
    have slot := h.table.valid req List.mem_cons_self
    cases slot with
    | pick =>
      simp only [current,resolve,TurnTable.fallback,port.free,port.rank,Int.toNat_natCast,
        Action.width,exits,cast,operand,Nat.zero_ne_one,ite_false,show (0:ℕ) ≠ 2 by decide]
      omega
    | direct i hi =>
      obtain ⟨a,c⟩ := e.sizes _ (List.mem_append_left _ (List.get_mem _ ⟨i,hi⟩))
      have xlo := e.lc
      have xs := Nat.size_le_size (show r.refs.X+2*i ≤ r.top by omega)
      simp only [List.get_eq_getElem] at a c
      simp only [current,resolve,TurnTable.direct,(h.table.cold i hi).pair_eq,ite_true,
        Action.width,exits,cast,operand]
      omega
    | hot i j hi hj _ =>
      obtain ⟨a,c⟩ := e.sizes _ (List.mem_append_left _ (List.get_mem _ ⟨i,hi⟩))
      obtain ⟨u,v⟩ := e.sizes _ (List.mem_append_right _ (List.get_mem _ ⟨j,hj⟩))
      have xlo := e.lc
      have ylo := e.lh
      have xs := Nat.size_le_size (show r.refs.X+2*i ≤ r.top by omega)
      have ys := Nat.size_le_size (show r.refs.Y+2*j ≤ r.top by omega)
      simp only [List.get_eq_getElem] at a c u v
      simp only [current,resolve,TurnTable.trial,(h.table.cold i hi).pair_eq,
        (h.table.hot j hj).pair_eq,port.tags,Int.toNat_natCast,show (2:ℕ) ≠ 1 by decide,
        ite_false,ite_true,Action.width,exits,cast,operand]
      omega

theorem retain (path : Result P (exits b pc) s z d i a) (F : ℕ) : Old F s.mem z.mem := by
  have frame := path.preserved
  refine ⟨?_,fun j lo _ => frame.high j (by omega),frame.caller⟩
  intro j hj
  unfold fixed at hj
  rcases (show j ≤ 149 ∨ (158 ≤ j ∧ j ≤ 211) ∨ 220 ≤ j by omega) with l | k | k
  · exact frame.low j (by omega) l
  · exact frame.middle j k.1 k.2
  · exact frame.upper j k (by omega) (by omega)

theorem run (e : Base r) (h : Loop r pc rs x s d F) (site : Sites P b pc) :
    ∃ z, Result P (exits b pc) s z d rs.length (current s.mem rs) ∧ Local P s z (inspect r b pc) := by
  obtain ⟨z,path,mv,_⟩ := h.table.dispatch (h.ports e) h.live
    (P:=P) (e:=exits b pc) (by rw [h.site];exact site.header)
  obtain ⟨k,le,step⟩ := mv.run
  have upper := cost e h b
  exact ⟨z,path,⟨⟨k,le.trans upper,step⟩,mv.time.trans (Nat.add_le_add_left upper _),mv.live⟩⟩

theorem after (h : Loop r pc (item::rs) x s d F)
    (out : Result P (exits b pc) s z d (item::rs).length (current s.mem (item::rs))) :
    Tail r rs (d+3) z.mem ∧ TurnWinner.Invariant F r.width r.B r.t x z.mem := by
  have table := h.table.after out
  rw [NextTurn.current_advance] at table
  have h₁ := h.high
  have h₂ := h.endAt
  rw [List.length_cons] at h₂
  have inc := out.preserved.middle
  exact ⟨⟨h.old.trans (retain out r.floor) le_rfl,by omega,by omega,table⟩,
    h.incumbent.keep le_rfl le_rfl (fun i lo _ => out.preserved.high i (by omega))
      (inc _ (by decide) (by decide)) (inc _ (by decide) (by decide))
      (inc _ (by decide) (by decide))⟩

#print axioms inspect
#print axioms cost
#print axioms run
#print axioms after
end CVPRelease.RoundImage
