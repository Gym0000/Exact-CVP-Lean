import ExactCVP.ReleaseGridRAMKernel

/-! # Observing indirect traffic across variable-duration library calls

A returning path is valid with a halting prefix and no continuation.
Consequently every instruction strictly before its return is fetched
inside its own fragment. This lets us reuse the paid counter proofs
without making any assumption about code outside a call.
-/

namespace CVPRelease.GridRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open Edge (ExactRun Observed Log)
open Chunks (indirect blockLog)

variable {W : Window} {s u : Memory} {m n g d j i a : ℕ} {q : Grid.Width}

open LinftySVP.Algorithm (Instr step run_one run_halted step_halt)
open Chunks (Access Follows)

variable {t b : Text} {k l : ℕ} {E F : Finset ℕ} {P : Program} {x y v : State}

theorem live_prefix (law : run P k x = PMF.pure y) (live : y.halted = false)
    (le : j ≤ k) (hv : v ∈ (run P j x).support) : v.halted = false := by
  by_contra bad
  have stop : v.halted = true := Bool.eq_true_of_not_eq_false bad
  have mem : v ∈ (run P k x).support := by
    rw [← Nat.add_sub_of_le le, run_add]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨v, hv, by rw [run_halted _ _ _ stop]; simp⟩
  rw [law] at mem
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp mem
  exact bad live

/-- Equality of the fetched instruction with an instruction in the placed text. -/
theorem confined (path : Steps W t s u k) (hm : x.mem = s) (live : x.halted = false)
    (atPC : At P x.pc (fragment ctl (lowered t) x.pc))
    (hj : j < k) (hv : v ∈ (run P j x).support) :
    ∃ i ∈ fragment ctl (lowered t) x.pc, P[v.pc]? = some i := by
  let C := fragment ctl (lowered t) x.pc
  let Q : Program := List.replicate x.pc .halt ++ C
  have start : At Q x.pc C := by
    intro a _
    simp [Q, List.getElem?_append_right]
  obtain ⟨z, _, _, alive, spans⟩ := path x hm
  have law := (spans Q live start _ le_rfl).run
  have fetch : ∀ a < k, ∀ w ∈ (run Q a x).support,
      Q[w.pc]? = P[w.pc]? ∧ ∃ i ∈ C, P[w.pc]? = some i := by
    intro a ha w hw
    have on := live_prefix law (alive live) ha.le hw
    have next : ∀ z ∈ (step Q w).support, z.halted = false := by
      intro z hz
      apply live_prefix law (alive live) (show a+1 ≤ k from ha)
      rw [run_add]
      exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨w,hw,by rwa [run_one]⟩
    have lo : x.pc ≤ w.pc := by
      by_contra! lt
      have halt : Q[w.pc]? = some .halt := by
        rw [show Q = _ ++ C from rfl, List.getElem?_append_left (by simpa using lt)]
        simp [lt]
      rw [step_halt Q w on halt] at next
      have bad : true = false := next _ ((PMF.mem_support_pure_iff _ _).mpr rfl)
      contradiction
    have hi : w.pc < Q.length := by
      by_contra! ge
      rw [step, FasterSVP.RAM.step, ite_eq_right (by simp [on]), List.getElem?_eq_none ge] at next
      have bad : true = false := next _ ((PMF.mem_support_pure_iff _ _).mpr rfl)
      contradiction
    simp only [Q, List.length_append, List.length_replicate] at hi
    have offset : w.pc-x.pc < C.length := by omega
    have e₁ := start _ offset
    have e₂ : P[x.pc+(w.pc-x.pc)]? = C[w.pc-x.pc]? := atPC _ offset
    rw [Nat.add_sub_of_le lo] at e₁ e₂
    exact ⟨e₁.trans e₂.symm, _, List.getElem_mem offset, e₂.trans (List.getElem?_eq_getElem offset)⟩
  have reach : ∀ a ≤ k, ∀ w ∈ (run P a x).support, w ∈ (run Q a x).support := by
    intro a
    induction a with
    | zero => exact fun _ _ h => h
    | succ a ih =>
      intro ha w h
      rw [run_add] at h ⊢
      obtain ⟨z,hz,hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      have mem := ih (Nat.le_of_succ_le ha) z hz
      have eq : step Q z = step P z := by
        unfold step FasterSVP.RAM.step
        rw [(fetch a ha z mem).1]
      exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨z, mem, by rw [run_one, eq]; rwa [run_one] at hw⟩
  exact (fetch j hj v (reach j hj.le v hv)).2

def direct : Instr → Bool
  | .load .. | .store .. => false
  | _ => true

theorem silent (path : Steps W t s u k)
    (test : ∀ pc, (fragment ctl (lowered t) pc).all direct = true) :
    Observed t s (List.replicate k none) := by
  intro P x hm live placed j hj v hv
  rw [List.length_replicate] at hj
  obtain ⟨i,hi,e⟩ := confined path hm live placed hj hv
  have ok := List.all_eq_true.mp (test x.pc) i hi
  rw [e, List.getElem_replicate]
  cases i <;> first | rfl | contradiction

/-- A charged path and its real opcode observations, with the direct ticks
removed only when specifying the list of payload transfers. -/
def Traffic (W : Window) (t : Text) (s : Memory) (budget : ℕ) (E : Finset ℕ)
    (post : Memory → Prop) (events : List Access) : Prop :=
  ∃ u log, ExactRun W t s u (List.length log) E ∧ log.length ≤ budget ∧ post u ∧
    Observed t s log ∧ log.filterMap id = events

namespace Traffic
variable {post next : Memory → Prop} {es fs : List Access}

theorem of_direct (path : Runs W t s k E post)
    (test : ∀ pc, (fragment ctl (lowered t) pc).all direct = true) :
    Traffic W t s k E post [] := by
  obtain ⟨u, j, steps, hj, value, fr, pre⟩ := path
  refine ⟨u, List.replicate j none, ?_, by simpa using hj, value, silent steps test, ?_⟩
  · rw [List.length_replicate]
    exact ⟨steps, fr, pre⟩
  · clear steps hj pre
    induction j with
    | zero => rfl
    | succ j ih => exact ih

theorem seq (left : Traffic W t s k E post es)
    (right : ∀ u, SameOutside E s u → post u → Traffic W b u l F next fs) :
    Traffic W (.seq t b) s (k+l) (E ∪ F) next (es ++ fs) := by
  obtain ⟨v, x, px, hx, value, ox, ex⟩ := left
  obtain ⟨u, y, py, hy, out, oy, ey⟩ := right v px.frame value
  refine ⟨u, x++y, ?_, by rw [List.length_append]; omega, out, ox.seq px rfl oy, ?_⟩
  · rw [List.length_append]
    exact (px.enlarge Finset.subset_union_left).seq (py.enlarge Finset.subset_union_right)
  · rw [List.filterMap_append, ex, ey]

theorem mono (h : Traffic W t s k E post es) (sub : E ⊆ F) (le : k ≤ l)
    (out : ∀ u, SameOutside E s u → post u → next u) : Traffic W t s l F next es := by
  obtain ⟨u, log, path, bound, value, obs, eq⟩ := h
  exact ⟨u, log, path.enlarge sub, bound.trans le, out u path.frame value, obs, eq⟩

end Traffic

end CVPRelease.GridRAM
