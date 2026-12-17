module

public import RSA.RAM.Lib.Matrix.RT.Basic
public import RSA.RAM.Lib.Compose.Loop
public import RSA.RAM.Lib.Build.Table

/-! A small register traversal for leaves with an explicit register frame.
The body receives its index in 180. Unlike a scalar Job, it must explicitly
return that register unchanged. All loop bookkeeping has a separate frame. -/

@[expose] public section

namespace RSA.RAM.Lib.Loop

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.Machine.Primitives Compose

def walkRegs : Finset ℕ := {180,181,182,ctl}

def walkInit (n : ℕ) : Text := block [.const r[180] 0, .const r[181] (n : ℤ)]

def walkNext (n : ℕ) : Text := block
  [.const r[182] 1, .add r[180] r[180] r[182],
   .const r[181] (n : ℤ), .sub r[181] r[181] r[180]]

def walk (n : ℕ) (body : Text) : Text :=
  .seq (walkInit n) (.whilePos r[181] (.seq body (walkNext n)))

def walkTicks (n t : ℕ) : ℕ := 5+n*(t+7)

theorem walk_clean (n : ℕ) {b : Text} (h : coinFree (lowered b) = true) :
    coinFree (lowered (walk n b)) = true :=
  Build.clean_seq rfl (Build.clean_seq h rfl)

theorem walkRegs_sub : walkRegs ⊆ temps := by
  change ({180,181,182,256} : Finset ℕ) ⊆ temps
  simp [Finset.insert_subset_iff]

theorem walkInit_run {w : Window} {m : Memory} {n : ℕ}
    (room : ctl < w.hi) (hi : n ≤ w.hi) :
    Runs w (walkInit n) m 2 walkRegs (fun u => u 180 = 0 ∧ u 181 = (n : ℤ)) := by
  apply Runs.block
  · have width : addressBits n ≤ (w.env 0).width := address_word hi
    have h180 : 180 < w.hi := by change 256 < w.hi at room; omega
    have h181 : 181 < w.hi := by change 256 < w.hi at room; omega
    simp [walkInit, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, width, h180, h181,
      show bits (0 : ℤ) = 0 from rfl]
  · simp [walkInit, walkRegs, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [walkInit, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply]

theorem walkNext_run {w : Window} {m : Memory} {i n : ℕ}
    (room : ctl < w.hi) (hi : n ≤ w.hi) (lt : i < n) (idx : m 180 = (i : ℤ)) :
    Runs w (walkNext n) m 4 walkRegs
      (fun u => u 180 = ((i+1 : ℕ) : ℤ) ∧ u 181 = ((n-(i+1) : ℕ) : ℤ)) := by
  have wi : addressBits i ≤ (w.env 0).width := address_word (lt.le.trans hi)
  have wn : addressBits n ≤ (w.env 0).width := address_word hi
  have ws : bits ((i : ℤ)+1) ≤ (w.env 0).width := by
    exact_mod_cast (address_word (w := w) (lt.trans_le hi))
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width :=
    address_word (i := 1) (by change 256 < w.hi at room; omega)
  have h180 : 180 < w.hi := by change 256 < w.hi at room; omega
  have h181 : 181 < w.hi := by change 256 < w.hi at room; omega
  have h182 : 182 < w.hi := by change 256 < w.hi at room; omega
  apply Runs.block
  · simp [walkNext, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, idx, wi, wn, ws, w1, h180, h181, h182]
  · simp [walkNext, walkRegs, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [walkNext, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, idx,
      Nat.cast_sub lt]

theorem walk_run {w : Window} {m : Memory} {n t : ℕ} {body : Text} {E : Finset ℕ}
    (room : ctl < w.hi) (hi : n ≤ w.hi) (sub : walkRegs ⊆ E)
    (I : ℕ → Memory → Prop) (init : I 0 m)
    (stable : ∀ k {u v}, SameOutside walkRegs u v → I k u → I k v)
    (step : ∀ (i : Fin n) u, u 180 = (i.val : ℤ) → I i.val u →
      Runs w body u t E (fun v => I (i.val+1) v ∧ v 180 = (i.val : ℤ))) :
    Runs w (walk n body) m (walkTicks n t) E (fun u => I n u ∧ u 180 = (n : ℤ)) := by
  have first : Runs w (walkInit n) m 2 E (fun u => I 0 u ∧ u 180 = 0 ∧ u 181 = (n : ℤ)) :=
    (walkInit_run (m := m) room hi).mono sub le_rfl
    (fun u fr h => ⟨stable 0 fr init, h⟩)
  have price : walkTicks n t = 2+(n*((t+4)+3)+3) := by unfold walkTicks; ring
  rw [price]
  apply first.seq_same
  rintro u _ ⟨start, idx, guard⟩
  let J (j : ℕ) (v : Memory) := I (n-j) v ∧ v 180 = ((n-j : ℕ) : ℤ) ∧ v 181 = (j : ℤ)
  have begin : J n u := by simpa [J] using And.intro start (And.intro idx guard)
  have run := Runs.countdown (r := r[181]) (I := J) (ticks := t+4)
    (body := .seq body (walkNext n)) room (sub (by simp [walkRegs])) hi begin
    (fun _ _ h => h.2.2) (by
      intro j v h
      have fr := (SameOutside.refl walkRegs v).update (show ctl ∈ walkRegs by simp [walkRegs]) (1 : ℤ)
      exact ⟨stable _ fr h.1, by simpa [Finsupp.update_apply, show 180 ≠ ctl by decide] using h.2.1,
        by simpa [Finsupp.update_apply, show 181 ≠ ctl by decide] using h.2.2⟩) (by
      intro j v hj h
      let i : Fin n := ⟨n-(j+1), by omega⟩
      have succ : i.val+1 = n-j := by dsimp [i]; omega
      have left : n-(i.val+1) = j := by dsimp [i]; omega
      apply (step i v h.2.1 h.1).seq_same
      rintro z _ ⟨done, hz⟩
      exact (walkNext_run room hi i.isLt hz).mono sub le_rfl (fun a fr ha =>
        ⟨succ ▸ stable _ fr done, succ ▸ ha.1, left ▸ ha.2⟩))
  exact run.result (fun _ _ h => by simpa [J] using And.intro h.1 h.2.1)

/-- A numeric countdown need not be an address. Its full word cost is paid
explicitly, allowing a shape exponent to exceed the placement address. -/
theorem countdown_run {w : Window} {r : Fin 256} {body : Text} {m : Memory}
    {n ticks : ℕ} {E : Finset ℕ} {I : ℕ → Memory → Prop}
    (room : ctl < w.hi) (ctrl : ctl ∈ E) (wide : n.size ≤ (w.env 0).width) (init : I n m)
    (counter : ∀ j s, I j s → s r.val = (j : ℤ))
    (stable : ∀ j s, I j s → I j (s.update ctl 1))
    (round : ∀ j s, j < n → I (j+1) s → Runs w body s ticks E (I j)) :
    Runs w (.whilePos r body) m (n*(ticks+3)+3) E (I 0) := by
  let J := fun j s => j ≤ n ∧ I j s
  apply Runs.whilePos (I := J) room ctrl ⟨le_rfl,init⟩
  · intro j s h
    rw [counter j s h.2]
    exact ⟨by omega,(Nat.size_le_size h.1).trans wide⟩
  · intro j s h
    exact (round j s (by have := h.1; omega) h.2).result
      (fun u _ hu => ⟨Nat.le_trans (Nat.le_succ j) h.1,stable j u hu⟩)
  · intro s h
    exact stable 0 s h.2

end RSA.RAM.Lib.Loop
