import ExactCVP.ReleaseLookupPass

/-! Join the ordered read trace to the builder's functional certificate. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Lookup

variable {w : Window} {m u : Memory} {p q i j N b t : ℕ} {ws : List ℕ} {A : Fin N → ℕ}

/-- One physical read of each original input, in increasing offset order. -/
def inputs (p : ℕ) (A : Fin N → ℕ) : Ticket.Reads :=
  List.ofFn fun i : Fin N => (p+i.val, (A i : ℤ))

namespace Pass

abbrev body : Text := .seq Prefix.fetch (.seq Prefix.sumStep Prefix.advance)

def reads (p : ℕ) (ws : List ℕ) (i j : ℕ) : Ticket.Reads :=
  (List.range' i j).map fun a => (p+a, Prefix.word (Prefix.encode ws) a)

theorem reads_eq (p : ℕ) (A : Fin N → ℕ) : reads p (List.ofFn A) 0 N = inputs p A := by
  apply List.ext_getElem
  · simp [reads, inputs]
  intro i hi _
  have lt : i < N := by simpa [reads] using hi
  simp [reads, inputs, Prefix.word_encode (ws := List.ofFn A) (i := i) (by simpa only
    [List.length_ofFn] using lt)]

theorem round (h : Prefix.Layout w p q ws.length) (eq : i+(j+1) = ws.length)
    (bounded : ∀ a ∈ ws, a < 2^b) (width : b ≤ w.width)
    (d : Prefix.Descriptor m p q ws.length) (c : Prefix.Cursor i (j+1) m)
    (src : Prefix.Table m p ws.length (Prefix.word (Prefix.encode ws)))
    (acc : m 25 = (Prefix.mass ws i : ℤ)) :
    ∃ u, Ticket.Path w (Prefix.writes q ws.length) body m u 7
      [(p+i, Prefix.word (Prefix.encode ws) i)] ∧ Prefix.Cursor (i+1) j u ∧
      u 25 = (Prefix.mass ws (i+1) : ℤ) := by
  have hi : i < ws.length := by omega
  have word := (src i hi).trans (Prefix.word_encode hi)
  have wide : bits (m (p+i)) ≤ (w.env 0).width := by
    rw [word]
    exact data_word ((Nat.size_le.mpr (bounded _ (List.getElem_mem hi))).trans width)
  obtain ⟨v, read, cv, val⟩ := fetch h hi d c wide
  have cur : Prefix.cursorWrites ⊆ Prefix.writes q ws.length := Finset.subset_union_left
  have step : Prefix.stepWrites q ws.length ⊆ Prefix.writes q ws.length :=
    Finset.subset_union_right
  have dv := h.desc (read.frame.mono cur) d
  obtain ⟨y, store, total⟩ := add_store h hi bounded width dv.dst cv.index (val.trans word)
    ((read.frame 25 (by simp)).trans acc)
  obtain ⟨z, inc, done⟩ := advance h eq (cv.frame h.dst store.frame)
  rw [src i hi] at read
  exact ⟨z, (widenPath read cur).seq ((widenPath store step).seq (widenPath inc cur)),
    done, (inc.frame 25 (by simp)).trans total⟩

theorem loop (h : Prefix.Layout w p q ws.length) (eq : i+j = ws.length)
    (bounded : ∀ a ∈ ws, a < 2^b) (width : b ≤ w.width)
    (d : Prefix.Descriptor m p q ws.length) (c : Prefix.Cursor i j m)
    (src : Prefix.Table m p ws.length (Prefix.word (Prefix.encode ws)))
    (acc : m 25 = (Prefix.mass ws i : ℤ)) :
    ∃ u, Ticket.Path w (Prefix.writes q ws.length) (.whilePos r[20] body) m u
      (10*j+3) (reads p ws i j) := by
  have ctrl : ctl ∈ Prefix.writes q ws.length := by
    rw [Prefix.mem_writes]
    exact .inr (.inl rfl)
  induction j generalizing m i with
  | zero =>
    have off : ¬ 0 < m 20 := by simp [c.left]
    have word : bits (m 20) ≤ (w.env 0).width := by
      rw [c.left]
      exact Nat.zero_le _
    exact ⟨_, Ticket.Path.finish (r := r[20]) off h.room ctrl word⟩
  | succ j ih =>
    have on : 0 < m 20 := by simp [c.left]
    have word : bits (m 20) ≤ (w.env 0).width := by
      rw [c.left]
      exact address_word ((Nat.le_add_left (j+1) i).trans (eq.le.trans h.count))
    obtain ⟨v, step, next, total⟩ := round h eq bounded width d c src acc
    have fr := step.frame.update ctrl 1
    have cur : Prefix.Cursor (i+1) j (v.update ctl 1) := by
      constructor <;> simp [Finsupp.update_apply, show ctl = 256 from rfl, next.left,
        next.index, next.one]
    have keep : (v.update ctl 1) 25 = (Prefix.mass ws (i+1) : ℤ) := by
      simp [Finsupp.update_apply, show ctl = 256 from rfl, total]
    obtain ⟨z, rest⟩ := ih (i := i+1) (by omega) (h.desc fr d) cur
      (fun a ha => (h.source le_rfl fr ha).trans (src a ha)) keep
    rw [show 10*(j+1)+3 = 1+7+2+(10*j+3) by omega]
    exact ⟨z, Ticket.Path.more (r := r[20]) on h.room ctrl word step rest⟩

theorem path (h : Prefix.Layout w p q ws.length) (d : Prefix.Descriptor m p q ws.length)
    (src : WordsAt m p (Prefix.encode ws)) (bounded : ∀ a ∈ ws, a < 2^b)
    (width : b ≤ w.width) :
    ∃ u, Ticket.Path w (Prefix.writes q ws.length) Prefix.prefixText m u
      (Prefix.prefixCost ws.length) (reads p ws 0 ws.length) := by
  have zero := atom (Build.const_run (m := m) r[25] 0 h.room (E := Prefix.writes q ws.length)
    (by simp) (Nat.zero_le _))
  obtain ⟨v, init, c⟩ := start h (h.desc zero.frame d)
  have cur : Prefix.cursorWrites ⊆ Prefix.writes q ws.length := Finset.subset_union_left
  have f := zero.frame.trans (init.frame.mono cur)
  have data : Prefix.Table m p ws.length (Prefix.word (Prefix.encode ws)) := by
    simpa only [Prefix.length_encode] using Prefix.table_words src
  have acc : v 25 = (Prefix.mass ws 0 : ℤ) := by
    rw [init.frame 25 (by simp)]
    change (m.update 25 0) 25 = _
    simp
  obtain ⟨z, rest⟩ := loop h (Nat.zero_add _) bounded width (h.desc f d) c
    (fun a ha => (h.source le_rfl f ha).trans (data a ha)) acc
  rw [show Prefix.prefixCost ws.length = 1+(3+(10*ws.length+3)) by
    unfold Prefix.prefixCost; omega]
  exact ⟨z, zero.seq ((widenPath init cur).seq rest)⟩

/-- A shorter certificate for the same text cannot have returned earlier.
Place a halt after the fragment to compare the two live returns. -/
theorem same_memory {code : Text} {v : Memory} {k l : ℕ}
    (f : Steps w code m u k) (g : Steps w code m v l) (le : k ≤ l) : u = v := by
  let s : State := ⟨0, m, false, 0, 0⟩
  let image := fragment ctl (lowered code) 0
  let P := image ++ [.halt]
  have placed : At P s.pc (fragment ctl (lowered code) s.pc) := (At.self P).left
  obtain ⟨a, ma, pc, live, first⟩ := f s rfl
  obtain ⟨z, mz, _, live', second⟩ := g s rfl
  have ra := (first P rfl placed _ le_rfl).run
  have rz := (second P rfl placed _ le_rfl).run
  have eq : k = l := by
    by_contra ne
    have stop : P[a.pc]? = some .halt := by
      rw [pc, show s.pc = 0 from rfl, Nat.zero_add,
        show (lowered code).size = image.length from (fragment_length ..).symm]
      simp [P]
    have runH := step_halt P a (live rfl) stop
    rw [show l = k + (1 + (l-k-1)) by omega, run_add, ra, PMF.pure_bind,
      run_add, run_one, runH, PMF.pure_bind, run_halted _ _ _ rfl] at rz
    have hz : z = a.advance 1 a.pc a.mem true := (PMF.mem_support_pure_iff _ _).mp
      (by rw [rz]; simp)
    have := live' rfl
    rw [hz] at this
    contradiction
  rw [← eq, ra] at rz
  have same : a = z := (PMF.mem_support_pure_iff _ _).mp (by rw [← rz]; simp)
  exact ma.symm.trans ((congrArg (fun x : State => x.mem) same).trans mz)

end Pass

/-- Attach the exact physical read trace to the output of the checked prefix builder. -/
theorem build_path (hne : 0 < N) (h : Prefix.Layout w p q N)
    (d : Prefix.Descriptor m p q N) (src : WordsAt m p (Prefix.encode (List.ofFn A)))
    (reg : m 203 = (t : ℤ)) (bounded : ∀ i, A i < 2^b) (width : b + addressBits N ≤ w.width) :
    ∃ u, Ticket.Path w (Prefix.writes q N) Prefix.prefixText m u (Prefix.prefixCost N)
      (inputs p A) ∧ Built w m p q b A t u := by
  obtain ⟨v, k, f, le, built, _, _⟩ := build_runs hne h d src reg bounded width
  have trace := Pass.path (p := p) (q := q) (w := w) (m := m)
    (by simpa only [List.length_ofFn] using h) (by simpa only [List.length_ofFn] using d)
    src (bounded_list bounded) ((Nat.le_add_right ..).trans width)
  rw [List.length_ofFn, Pass.reads_eq] at trace
  obtain ⟨u, g⟩ := trace
  exact ⟨u, g, Pass.same_memory f g.steps le ▸ built⟩

end CVPRelease.Lookup
