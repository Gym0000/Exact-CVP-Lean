import ExactCVP.ReleaseRoundDispatch

/-! # Score the successful handoff and take the physical back edge -/
namespace CVPRelease.RoundImage
open LinftySVP.Algorithm (Program State Memory bits WellFormed)
open TurnTable (Request)
open Spec (Coeff)
open TurnWinner (Invariant)
open GroupWinner (Resident)
open FlagImage (Local Stage)
open OnlineLimit (improve)
variable {m n : ℕ}

structure Candidate (r : Core m n) (b : Branches) (pc : ℕ) (rs : List Request)
    (x : Option (Coeff n)) (d : ℕ) (y : Coeff n) (s : State) : Prop where
  site : s.pc = score b pc
  live : s.halted = false
  well : WellFormed s
  table : Tail r rs d s.mem
  result : ∃ p F : ℕ, s.mem 217 = (p:ℤ) ∧ s.mem 225 = (F:ℤ) ∧ r.floor ≤ F ∧
    F+r.charge rs ≤ r.top ∧ Guest.Clean F s.mem ∧ Resident F r.width s.mem (p,y) ∧
    Invariant F r.width r.B r.t x s.mem

def scoreFee (r : Core m n) (b : Branches) (pc : ℕ) :=
  TurnWinner.fee r.top (donePC b pc) r.width r.width m n +
    SmallDispatch.branchFee (head pc) r.top.size

variable {r : Core m n} {b : Branches} {s z u : State} {P : Program}
    {pc d F i : ℕ} {rs : List Request} {item : Request} {x : Option (Coeff n)} {y : Coeff n}

theorem exists_best (r : Core m n) (x : Option (Coeff n)) (y : Coeff n) :
    improve r.B r.t x (some y) ≠ none := by
  cases x <;> simp [improve]

theorem update (base : Base r) (loc : Sites P b pc) (h : Candidate r b pc rs x d y s) :
    ∃ z, Local P s z (scoreFee r b pc) ∧ Ready r pc rs (improve r.B r.t x (some y)) z := by
  obtain ⟨p,F,ptr,free,low,room,clean,row,prev⟩ := h.result
  have args : TurnWinner.Args F r.width r.matrix r.target r.B r.t (p,y) s.mem :=
    ⟨base.data h.table.old low,ptr,row,free⟩
  have save : bits (s.mem 220) ≤ r.width := by
    rw [h.table.old.regs _ (by unfold fixed;decide)];exact base.scale
  have last : s.pc+63 ≤ donePC b pc := by rw [h.site,donePC,send,back];omega
  obtain ⟨u,run,addr,done,winner⟩ := TurnWinner.step args prev save h.live
      (P:=P) (by rw [h.site];exact loc.update) last
  have upper := Nat.le_of_add_right_le room
  have valid := TurnWinner.fee_mono (m:=m) (n:=n) upper (le_refl (donePC b pc))
    (le_refl r.width) (le_refl r.width)
  have edge : P[u.pc]? = some (.jmpPos 212 (head pc)) := by rw [addr,h.site];exact loc.again
  obtain ⟨z,jump,mem,whereAt⟩ := SmallDispatch.branch 212 (by decide) done.frontier
    (Nat.size_le_size upper) run.live edge
  have pos : 0 < F := (by decide : 0 < 265).trans_le (base.floor.trans low)
  rw [ite_eq_left pos] at whereAt
  have paid : Local P s u (TurnWinner.fee r.top (donePC b pc) r.width r.width m n) := by
    obtain ⟨j,le,path⟩ := run.run
    exact ⟨⟨j,le.trans valid,path⟩,run.time.trans (Nat.add_le_add_left valid _),run.live⟩
  have same (i : ℕ) (hi : 257 ≤ i) : z.mem i = s.mem i :=
    mem.symm ▸ done.preserved.2.2 i hi
  have bank (i : ℕ) (lo : 100 ≤ i) (hi : i < 200) (other : i < 169 ∨ 171 < i) :
      z.mem i = s.mem i := by rw [mem];exact done.preserved.1 i lo hi other
  have keep : Old r.floor s.mem z.mem := by
    refine ⟨?_,fun i hi _ => same i (by omega),same 257 le_rfl⟩
    intro i use
    unfold fixed at use
    by_cases lt : i < 200
    · exact bank i (by omega) lt (by omega)
    · rw [mem];exact done.preserved.2.1 i (by omega) (by omega)
  have next := h.table.restore base keep (bank 150 (by decide) (by decide) (by decide))
    (bank 151 (by decide) (by decide) (by decide))
  refine ⟨z,paid.join jump,d,F,next,whereAt,jump.live,(paid.join jump).well h.well,
    mem.symm ▸ done.frontier,?_,low,room,mem.symm ▸ winner,fun _ => exists_best r x y⟩
  have floor := base.floor
  exact fun i hi => (same i (by omega)).trans (clean i hi)

#print axioms exists_best
#print axioms update
end CVPRelease.RoundImage
