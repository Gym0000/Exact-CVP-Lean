module

public import CVP.ResidentFuel

/-! # Iterated correction on a single placed program

The body is independent of the cap and the instance. The caller provides
a word at the end of the saved header. A final improving pass which
uses up the budget is discarded, exactly as in `FixedMoves.correct`.
-/

@[expose] public section
namespace CVP.ResidentFuel

open LinftySVP.Algorithm CVPBase.RAM CVPBase.Distance CVPBase.Selection
open FixedMoves ResidentRound

variable {m n base cp up e K g v cap : ℕ} {P : Program} {l : Rows.Layout}
  {mem : Memory} (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
  (c : Fin n → ℤ) (us : List (Fin n → ℤ))

def rateBound (e : ℕ) (l : Rows.Layout) (base cp up N K g bitsBound : ℕ) :=
  max (Row.rate (width e base N K)) (ResidentRound.rate B t (e+10) l base cp up N g bitsBound)

def stepBound (m n N cap : ℕ) := cap * (ResidentRound.steps m n N + 9) + 7

def result (n cp : ℕ) (r : Memory) : Option (Fin n → ℤ) :=
  if r 3 = 0 then some (point n cp r) else none

/-- The entry budget is exact. A successful result is read back from
the current point. On failure the updated point is not accepted. -/
structure Return (l : Rows.Layout) (base cp up cap : ℕ) (mem r : Memory) : Prop where
  outcome : result n cp r = (correct B t us cap c).1
  tag : r 3 = 0 ∨ r 3 = -1
  remaining : r (base+(0::us).length+8) = ↑(cap-(correct B t us cap c).2)
  next : Input B t (point n cp r) us l base cp up r
  registers : ∀ j, 18 ≤ j → j < 28 → r j = mem j
  gap : ∀ j, base+(0::us).length ≤ j → j < l.coeff →
    j ≠ base+(0::us).length+8 → r j = mem j
  frame : ∀ j, l.coeff+(0::us).length*n ≤ j →
    (j < cp ∨ cp+n ≤ j) → r j = mem j

private theorem loop_jump {N w : ℕ} (op : P[e+119]? = some (.jmpPos 3 e))
    (bound : Control e base N K w) (i : ℕ) (hi : i < N) (idx : mem 3 = ↑i) :
    Path P (cp+n) (Row.rate w) (e+119) mem (if i = 0 then e+120 else e) mem 1 := by
  refine .one op rfl ?_ ?_
  · by_cases h : i = 0
    · simp [FasterSVP.RAM.Instr.exec,idx,h]
    · simp [FasterSVP.RAM.Instr.exec,idx,h,Nat.pos_of_ne_zero h]
  · change 3 + e.size + bits (mem 3) ≤ Row.rate w
    rw [idx]
    change 3 + e.size + i.size ≤ Row.rate w
    have := (Nat.size_le_size (by omega : i ≤ base+N+8)).trans bound.last
    have := (Nat.size_le_size (by omega : e ≤ e+120)).trans bound.target
    unfold Row.rate; omega

/-- One genuine charge and write to the counter, followed by the
generated, scored and committed correction pass, including its jump. -/
theorem pass (place : Structured.At P e (code e))
    (h : Input B t c us l base cp up mem)
    (room : base + (0::us).length + 9 ≤ l.coeff)
    (fuel : mem (base+(0::us).length+8) = ↑(cap+1)) (le : cap+1 ≤ K)
    (mat : ∀ i j, (B i j).num.natAbs.size ≤ g)
    (target : ∀ i, (t i).num.natAbs.size ≤ g)
    (hc : ∀ j, bits (c j) ≤ v) (hu : ∀ u ∈ 0 :: us, ∀ j, bits (u j) ≤ v) :
    let N := (0 :: us).length
    ∃ r k, k ≤ ResidentRound.steps m n N + 9 ∧
      Path P (cp+n) (rateBound B t e l base cp up N K g v) e mem
        (if index B t us c = 0 then e+120 else e) r k ∧
      Input B t (advance B t us c) us l base cp up r ∧
      r 3 = ↑(index B t us c) ∧ r (base+N+8) = ↑cap ∧
      (∀ j, 18 ≤ j → j < 28 → r j = mem j) ∧
      (∀ j, base+N ≤ j → j < l.coeff → j ≠ base+N+8 → r j = mem j) ∧
      ∀ j, l.coeff+N*n ≤ j → (j < cp ∨ cp+n ≤ j) → r j = mem j := by
  intro N
  have gateAt : Structured.At P e (gate e) := place.left.left
  have call : Structured.At P (e+10) (ResidentRound.code (e+10)) := place.left.right
  have back : P[e+119]? = some (.jmpPos 3 e) := place.right 0 (by simp)
  have low := h.source.header.low
  have bound := bounds e N K low
  have hl : l.coeff+N*n ≤ cp := h.source.currentLow
  change base+N+9 ≤ l.coeff at room
  obtain ⟨a,gatePath,now,saved⟩ :=
    decrement gateAt bound h.source.header.table h.source.header.length fuel le
  have input : Input B t c us l base cp up a := by
    refine h.congr (fun j hj hj' => saved j (by omega) (by omega)) ?_
      (fun j hj => saved j (by omega) (by omega))
    intro j hj
    exact saved _ (by omega) (by omega)
  obtain ⟨r,k,hk,body,out⟩ := ResidentRound.path B t c us call input mat target hc hu
  change k ≤ ResidentRound.steps m n N at hk
  have hi : index B t us c < N := (List.getElem?_eq_some_iff.mp (chosen_spec B t us c).found).choose
  have jump := loop_jump (cp := cp) (n := n) back bound _ hi out.answer.idx
  refine ⟨r, 8+k+1, by omega, ?_, out.next,out.answer.idx,
    (out.gap _ (by omega) (by omega)).trans now, ?_, ?_, ?_⟩
  · exact (((gatePath.widen (by omega)).mono_rate (le_max_left ..)).seq
      (body.mono_rate (le_max_right ..))).seq (jump.mono_rate (le_max_left ..))
  · exact fun j hj hj' => (out.registers j hj hj').trans (saved j (by omega) (by omega))
  · exact fun j hj hj' ne => (out.gap j hj hj').trans (saved j (by omega) ne)
  · exact fun j hj hj' => (out.frame j hj hj').trans (saved j (by omega) (by omega))

theorem loop (place : Structured.At P e (code e))
    (h : Input B t c us l base cp up mem)
    (room : base + (0::us).length + 9 ≤ l.coeff)
    (fuel : mem (base+(0::us).length+8) = ↑cap) (le : cap ≤ K)
    (mat : ∀ i j, (B i j).num.natAbs.size ≤ g)
    (target : ∀ i, (t i).num.natAbs.size ≤ g)
    (hc : ∀ j, bits (c j) ≤ v) (hu : ∀ u ∈ 0 :: us, ∀ j, bits (u j) ≤ v) :
    let N := (0 :: us).length
    ∃ r k, k ≤ stepBound m n N cap ∧
      Path P (cp+n) (rateBound B t e l base cp up N K g (v+2*cap)) e mem
        (e+120) r k ∧ Return B t c us l base cp up cap mem r := by
  intro N
  have low := h.source.header.low
  have hl : l.coeff+N*n ≤ cp := h.source.currentLow
  change base+N+9 ≤ l.coeff at room
  induction cap generalizing mem c v with
  | zero =>
    have gateAt : Structured.At P e (gate e) := place.left.left
    obtain ⟨r,path,tag⟩ := exhausted gateAt (bounds e N K low)
      h.source.header.table h.source.header.length (by simp [N]) fuel
    have same : ∀ i, 8 ≤ i → r i = mem i := fun _ hj => path.frame hj
    have eq : point n cp r = c := funext fun j =>
      (same _ (by omega)).trans (h.source.current j)
    refine ⟨r,7,by simp [stepBound], (path.widen (by omega)).mono_rate (le_max_left ..),
      ?_,.inr tag,?_,?_,?_,?_,?_⟩
    · simp [correct,result,tag]
    · exact (same _ (by omega)).trans fuel
    · rw [eq]
      exact h.congr (fun _ hj _ => same _ (by omega))
        (fun _ _ => same _ (by omega)) (fun _ hj => same _ (by omega))
    · exact fun _ hj _ => same _ (by omega)
    · exact fun _ hj _ _ => same _ (by omega)
    · exact fun _ hj _ => same _ (by omega)
  | succ cap ih =>
    obtain ⟨a,k,hk,p,next,idx,count,regs,gap,frame⟩ :=
      pass (v := v+2*(cap+1)) B t c us place h room fuel le mat target
        (fun j => (hc j).trans (Nat.le_add_right ..))
        (fun u h' j => (hu u h' j).trans (Nat.le_add_right ..))
    change k ≤ ResidentRound.steps m n N + 9 at hk
    by_cases stop : index B t us c = 0
    · rw [ite_eq_left stop] at p
      have fixed := (stationary_iff B t us c).mpr stop
      have eq : point n cp a = c := (funext next.source.current).trans fixed
      have zero : a 3 = 0 := by rw [idx,stop]; rfl
      refine ⟨a,k,?_,p,?_,.inl zero,?_,?_,regs,gap,frame⟩
      · rw [stepBound,Nat.succ_mul]; omega
      · simp [correct,result,zero,eq,stop]
      · simpa [correct,stop] using count
      · rw [eq,← fixed] -- the stable point supplies the next invocation
        exact next
    · rw [ite_eq_right stop] at p
      obtain ⟨r,j,hj,q,out⟩ := ih (advance B t us c) next count (by omega)
        (advance_bits B t c us hc hu) (fun u h' i => (hu u h' i).trans (Nat.le_add_right ..))
      rw [show v+2+2*cap = v+2*(cap+1) by omega] at q
      refine ⟨r,k+j,?_,p.seq q,?_,out.tag,?_,out.next,?_,?_,?_⟩
      · rw [stepBound,Nat.succ_mul]
        unfold stepBound at hj
        omega
      · simpa only [correct,ite_eq_right stop] using out.outcome
      · simpa only [correct,ite_eq_right stop,Nat.add_sub_add_right] using out.remaining
      · exact fun i i1 i2 => (out.registers i i1 i2).trans (regs i i1 i2)
      · exact fun i i1 i2 i3 => (out.gap i i1 i2 i3).trans (gap i i1 i2 i3)
      · exact fun i i1 i2 => (out.frame i i1 i2).trans (frame i i1 i2)

/-- A fixed program with an actual halt following the placed fragment. -/
def host : Program := code 0 ++ [.halt]

@[simp] theorem length_host : host.length = 121 := rfl

theorem complete (h : Input B t c us l base cp up mem)
    (room : base + (0::us).length + 9 ≤ l.coeff)
    (fuel : mem (base+(0::us).length+8) = ↑cap)
    (mat : ∀ i j, (B i j).num.natAbs.size ≤ g)
    (target : ∀ i, (t i).num.natAbs.size ≤ g)
    (hc : ∀ j, bits (c j) ≤ v) (hu : ∀ u ∈ 0 :: us, ∀ j, bits (u j) ≤ v) :
    let N := (0::us).length
    let steps := stepBound m n N cap
    ∃ r, run host (steps+1) (init mem) = PMF.pure r ∧ r.halted = true ∧
      Return B t c us l base cp up cap mem r.mem ∧
      r.time ≤ steps * rateBound B t 0 l base cp up N cap g (v+2*cap) + 1 ∧
      r.peak ≤ space mem + 2 * r.time := by
  have place : Structured.At host 0 (code 0) := (Structured.At.self host).left
  obtain ⟨a,k,hk,p,out⟩ := loop B t c us place h room fuel le_rfl mat target hc hu
  obtain ⟨r, law, halted, eq, time, peak⟩ := p.halt (by rfl) (Nat.add_le_add_right hk 1)
  exact ⟨r,law,halted,eq.symm ▸ out,
    time.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _),peak⟩

end CVP.ResidentFuel
