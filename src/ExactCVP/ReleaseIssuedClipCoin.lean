import ExactCVP.ReleaseIssuedClipBoundary

/-! # A single fair guest with an accepted and a malformed branch -/

namespace CVPRelease.IssuedClip.Boundary

open LinftySVP.Algorithm (Program State run init execute run_add run_halted coin loadBits
  EveryExecution)
open LinftySVP.Algorithm.Structured (At testState testState_pc)
open LinftySVP.Layered (test_run)
open Decode.Boundary (guest tagged redundant Resident write_run stored)
open QueryRAM.Boundary (left signed_values)
open Spec (svpBits Coeff)
open ShortBits (cap)

/-- A coin selects between a bad length and the redundant signed encoding.
The second writer starts at 4, after the first writer's halt. -/
def coinGuest : Program :=
  [.randBit 18,.jmpPos 18 4] ++ (guest [0] ++ guest (tagged (true :: redundant)))

def message (b : Bool) : List ℤ := if b then tagged (true :: redundant) else [0]

noncomputable def start := init (loadBits (svpBits call.query))
noncomputable def toss (b : Bool) := Fresh.writeState start 18 (Fresh.bitValue b) 0
noncomputable def branch (b : Bool) := testState 18 4 (toss b)

theorem branch_pc (b : Bool) : (branch b).pc = if b then 4 else 2 := by
  simp [branch,testState_pc,toss,Fresh.writeState,FasterSVP.RAM.State.advance,Fresh.bitValue,
    start,init,FasterSVP.RAM.init]
  cases b <;> decide

theorem coin_writer (b : Bool) :
    ∃ t, run coinGuest ((message b).length+1) (branch b) = PMF.pure t ∧
      t.halted = true ∧ Resident 0 (message b) t.mem := by
  have self : At coinGuest 0 coinGuest := by intro i _; rw [Nat.zero_add]
  unfold coinGuest at self
  have site : At coinGuest (branch b).pc (guest (message b)) := by
    rw [branch_pc]
    cases b
    · exact self.right.left
    · exact self.right.right
  obtain ⟨t,path,stop,data,_⟩ := write_run (s := branch b) rfl site
  exact ⟨t,path,stop,data⟩

def optional (b : Bool) : Option (Coeff 2) := if b then some ![-1,0] else none

theorem coin_reply (b : Bool) (t : State) (data : Resident 0 (message b) t.mem) :
    Decode.reply 2 (cap (length call)) t.mem = optional b := by
  cases b
  · have head : t.mem 0 = 0 := data 0 (by decide)
    have off : Decode.marked (cap (length call)) t.mem ≠ true := by
      simp [Decode.marked,head]
    rw [Decode.reply,Decode.stream,ite_eq_right off]
    rfl
  · let fields : List CVPBase.Encoding.Signed := [⟨[false,true],true⟩,⟨[],true⟩]
    exact (Decode.reply_some_iff (by decide : 0 < 2)).mpr
      ⟨fields,stored (bs := true :: redundant) data,Issued.Boundary.room,by decide⟩

/-- The finite clock is constructed from the two real terminal states.
Both branches halt, though their lengths and bills differ. -/
theorem coin_trial :
    let x := svpBits call.query
    ∃ T, EveryExecution coinGuest x (T+1) T T (fun _ => True) ∧
      Decode.kernel coinGuest x T 2 = coin.map optional := by
  intro x
  choose t valid using coin_writer
  let N := (message false).length + (message true).length + 4
  let T := N + (t false).time + (t false).peak + (t true).time + (t true).peak
  have first : run coinGuest 1 start = coin.map toss := Fresh.coin_run (d := 18) rfl rfl
  have branchLaw (b : Bool) : run coinGuest T (toss b) = PMF.pure (t b) := by
    have jump : run coinGuest 1 (toss b) = PMF.pure (branch b) :=
      test_run (r := 18) (target := 4) rfl rfl
    have enough : 1 + ((message b).length+1) ≤ T := by unfold T N; cases b <;> omega
    conv_lhs => rw [← Nat.add_sub_of_le enough, Nat.add_assoc, run_add, jump, PMF.pure_bind,
      run_add, (valid b).1, PMF.pure_bind, run_halted _ _ _ (valid b).2.1]
  have law : execute coinGuest x (T+1) = coin.map t := by
    change run coinGuest (T+1) start = _
    rw [Nat.add_comm,run_add,first,PMF.bind_map]
    exact CVPRelease.Flow.bind_on (fun b _ => branchLaw b)
  refine ⟨T,?_,?_⟩
  · intro a ha
    rw [law] at ha
    obtain ⟨b,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
    exact ⟨(valid b).2.1,by unfold T; cases b <;> omega,by unfold T; cases b <;> omega,trivial⟩
  · rw [Decode.kernel,law,PMF.map_comp]
    exact Flow.map_on (fun b _ => coin_reply b _ (valid b).2.2)

def coinHost : Program := [.halt,.halt,.halt] ++ program 3 coinGuest ++ [.randBit 18,.halt]

/-- Fair two-atom law of the *pair* of physical observations after clipping.
The two atoms differ both in status and in the stored coefficient. -/
theorem mixed (old : ℕ → ℤ) :
    ∃ T μ ν, Run coinHost coinGuest (initial old 1) 258 264 268 287 282 285 1 6
      left basis call T μ ν ∧
      ν.map (fun v => (Issued.read 2 v.state.mem,output 2 v.state.mem)) =
        coin.map (fun b => (optional b, if b then ![-4,-2] else (0 : Coeff 2))) := by
  obtain ⟨T,bounds,law⟩ := coin_trial
  obtain ⟨input,reserve,_⟩ := entry old 1
  have site : At coinHost (initial old 1).pc (program (initial old 1).pc coinGuest) :=
    embedded [.halt,.halt,.halt] coinGuest [.randBit 18,.halt]
  have fit : 2 ≤ length call := le_trans (by decide) Issued.Boundary.long
  obtain ⟨μ,ν,h⟩ := total (c := call) layout reserve input scaled.pos scaled.entry
    signed_values.symm (by decide) fit rfl le_rfl site bounds
  refine ⟨T,μ,ν,h,?_⟩
  rw [h.jointLaw,law,PMF.map_comp]
  apply Flow.map_on
  intro b _
  cases b
  · exact Prod.ext rfl (absent ..)
  · refine Prod.ext rfl ?_
    change Moves.clip basis 1 (call.decode ![-1,0]) = ![-4,-2]
    rw [decoded,scaled.clip_eq,score,ite_eq_left (by decide)]

end CVPRelease.IssuedClip.Boundary
