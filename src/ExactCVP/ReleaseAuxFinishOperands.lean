import ExactCVP.ReleaseForestRun
import ExactCVP.ReleaseTabAllocate
import ExactCVP.ReleaseProjectForest
import ExactCVP.ReleaseForestArgs
import ExactCVP.ReleaseTransfers

/-! An operand certificate for straight-line fragments. The machine's
standard instruction bounds omit store payloads and loaded values. The
local safeBlock proof includes both, even in initially dirty memory. -/

namespace CVPRelease.AuxFinish

open LinftySVP.Algorithm (Program State Memory run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt RowAt)
open Spec (Basis Coeff)
open ForestLoop (Batch cursor)

open LinftySVP.Algorithm.Structured (Op Deterministic locations Event)
open LinftySVP.Algorithm (bits_add_bound bits_sub_bound bits_mul_bound bits_emod_bound)
open TabSelect (WordTrace)

variable {W : Window} {d n k : ℕ} {m u v : Memory} {T U : Text} {E G : Finset ℕ}

private theorem changed (o : Op) (det : ∀ i, o ≠ .fairBit i)
    (ok : ∀ z ∈ operands m o.instruction, bits z ≤ d) (q : ℕ) :
    o.eval m false q = m q ∨ bits (o.eval m false q) ≤ 2*d+1 := by
  have put (p : ℕ) (x : ℤ) (small : bits x ≤ 2*d+1) :
      m.update p x q = m q ∨ bits (m.update p x q) ≤ 2*d+1 := by
    by_cases eq : q = p
    · exact .inr (by simpa [eq] using small)
    · exact .inl (by simp [Finsupp.update_apply,eq])
  cases o <;> simp only [Op.instruction,operands,List.forall_mem_cons,
    List.not_mem_nil,false_implies,implies_true,and_true] at ok
  · exact put _ _ (by omega)
  · exact put _ _ ((bits_add_bound _ _ ok.1 ok.2).trans (by omega))
  · exact put _ _ ((bits_sub_bound _ _ ok.1 ok.2).trans (by omega))
  · exact put _ _ ((bits_mul_bound _ _).trans (by omega))
  · exact put _ _ ((Nat.size_le_size (Int.natAbs_ediv_le_natAbs ..)).trans
      (ok.1.trans (by omega)))
  · exact put _ _ ((bits_emod_bound _ _).trans (by omega))
  · exact put _ _ (ok.2.trans (by omega))
  · exact put _ _ (ok.2.trans (by omega))
  · exact (det _ rfl).elim

/-- All operand and changed-cell bounds persist under relocation and an
increase in the data allowance. -/
def Bounded (W : Window) (T : Text) (m : Memory) (n : ℕ) : Prop :=
  ∀ d, (W.env 0).width ≤ d → ∀ (P : Program) (s : State), s.mem = m → s.halted = false →
    At P s.pc (fragment ctl (lowered T) s.pc) → WordTrace P s n (2*d+1)

theorem block_bounds {ops : Ops} (safe : safeBlock W ops m) :
    Bounded W (block ops) m ops.length := by
  induction ops generalizing m with
  | nil =>
    rintro d _ P s rfl _ _
    constructor
    · intro j hj; exact (Nat.not_lt_zero _ hj).elim
    · intro j hj v hv q
      obtain rfl := Nat.eq_zero_of_le_zero hj
      obtain rfl : v = s := (PMF.mem_support_pure_iff ..).mp hv
      exact .inl rfl
  | cons op rest ih =>
    rintro d le P s rfl live site
    let o := op.lower bank 0
    let c := Deterministic.atom ctl o safe.1
    have code : At P s.pc (fragment ctl (.atom o) s.pc) := site.first
    have fetch : P[s.pc]? = some o.instruction := by
      simpa [fragment,locations,Event.instruction] using code 0 (by simp [fragment,locations])
    have first : run P 1 s = PMF.pure (c.result s) := c.correct P s live code
    have ok (x : ℤ) (hx : x ∈ operands s.mem o.instruction) : bits x ≤ d :=
      (safe.2.1.2 x hx).trans le
    have head : WordTrace P s 1 (2*d+1) := by
      constructor
      · intro j hj v hv _ i f x hx
        obtain rfl := Nat.lt_one_iff.mp hj
        obtain rfl : v = s := (PMF.mem_support_pure_iff ..).mp hv
        obtain rfl := Option.some.inj (f.symm.trans fetch)
        exact (ok _ hx).trans (by omega)
      · intro j hj v hv q
        rcases Nat.eq_or_lt_of_le hj with rfl | lt
        · rw [first, PMF.mem_support_pure_iff] at hv
          subst v
          exact changed o safe.1 ok q
        · obtain rfl := Nat.lt_one_iff.mp lt
          obtain rfl : v = s := (PMF.mem_support_pure_iff ..).mp hv
          exact .inl rfl
    rw [List.length_cons,Nat.add_comm]
    exact TabAllocate.join_trace first head
      (ih safe.2.2 d le P (c.result s) rfl (c.result_running s live) site.second)

structure Checked (W : Window) (T : Text) (m u : Memory) (n : ℕ) (E : Finset ℕ) : Prop
    extends ExactRun W T m u n E where
  bounded : Bounded W T m n

theorem Checked.blockRun (ops : Ops) (safe : safeBlock W ops m) (wr : writesIn E ops m) :
    Checked W (block ops) m (evalBlock ops m) ops.length E :=
  ⟨ExactRun.ofBlock ops safe wr, block_bounds safe⟩

theorem Checked.join (x : Checked W T m u n E) (y : Checked W U u v k G) :
    Checked W (.seq T U) m v (n+k) (E ∪ G) := by
  refine ⟨TabAllocate.ExactRun.join x.toExactRun y.toExactRun, ?_⟩
  intro d le P s mem live site
  obtain ⟨a,same,pc,on,path⟩ := x.steps s mem
  have law := (path P live site.first _ le_rfl).run
  exact TabAllocate.join_trace law (x.bounded d le P s mem live site.first)
    (y.bounded d le P a same (on live) (pc ▸ site.second))

theorem Checked.grow (x : Checked W T m u n E) (sub : E ⊆ G) : Checked W T m u n G :=
  ⟨x.toExactRun.enlarge sub,x.bounded⟩

#print axioms block_bounds
#print axioms Checked.join
end CVPRelease.AuxFinish
