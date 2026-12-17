import ExactCVP.ReleaseIncumbentWidth
import ExactCVP.ReleaseIncumbentReads
import ExactCVP.ReleaseIncumbentSchedule

/-! # Contracts with internally derived resource parameters -/

namespace CVPRelease.Incumbent

open CVP.Checks.AVW.Minimum (Coord)
open CVP.Checks.AVW.Vectors (TripleIndex)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)

variable {a b c d T X Y Z w : ℕ} {W : Window} {m u : Memory}
    {J : Split.IntInput a b c d} {g : Split.BlockId a b c T}
    {p : TripleIndex a b c} {q : Option (TripleIndex a b c)} {o : Option (Coord T)}

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {H : Program} {s t : State} {L : ℕ}

/-- An entirely physical reader. The tag suppresses the data fields of
an empty incumbent. No key read is used to recover an index. -/
def observe (a b c : ℕ) (m : ℕ → ℤ) : Option (TripleIndex a b c) :=
  if m 141 = 1 then
    if h : (m 142).toNat < a ∧ (m 143).toNat < b ∧ (m 144).toNat < c then
      some (⟨_,h.1⟩,⟨_,h.2.1⟩,⟨_,h.2.2⟩)
    else none
  else none

theorem Cached.observe_eq (old : Cached J q m) : observe a b c m = q := by
  cases q with
  | none =>
    change m 141 = 0 at old
    simp [observe,old]
  | some t =>
    obtain ⟨flag,x,y,z,_⟩ := old
    simp [observe,flag,x,y,z]

theorem Cached.accurate (old : Cached J q m) (e : q = some p) :
    m 145 = J.cost p ∧ bits (m 145) ≤ keyWidth (rowWidth J) d := by
  subst q
  have k := old.2.2.2.2
  exact ⟨k,by rw [k]; exact (row_fit J).cost_bits p⟩

theorem placed_code (before after : Program) :
    At (before ++ code before.length ++ after) before.length (code before.length) := by
  intro i hi
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]

/-- The code takes no width or limit registers. All bounds in this
contract are computed from the instance, the bases and the absolute PC. -/
theorem execute (ht : 0 < T) (high : High X Y Z) (h : Input J X Y Z g q o s.mem)
    (live : s.halted = false) (here : At H s.pc (code s.pc)) :
    let r := Split.prefer J.cost q ((J.search ht).candidate g o)
    let w := rowWidth J
    let W := window a b c d T X Y Z w
    let k := ticks J ht g q o
    let E := footprint J ht g q o
    let A := addrWidth a b c d T X Y Z s.pc
    Runs W text s.mem k writes (Input J X Y Z g r o) ∧
    Chunks.Follows H s (accessLog J ht X Y Z g q o) ∧
    ∃ z, Return W (s.pc+75) H s z 75 k E ∧
      run H k s = PMF.pure z ∧ z.pc = s.pc+75 ∧ z.halted = false ∧
      PrefixIn text s.mem k E ∧ SameOutside writes s.mem z.mem ∧
      LinkedBounds.PrefixBounds H s k W.hi (2*w+A+5) ∧
      Adaptive.Move H E (budget a b c d T X Y Z w s.pc) s z ⟨k,z.time-s.time⟩ ∧
      k ≤ 14*d+45 ∧ z.time ≤ s.time + unitBound A w * (14*d+45) ∧
      Input J X Y Z g r o z.mem ∧ observe a b c z.mem = r ∧
      ∀ p, r = some p → z.mem 145 = J.cost p ∧ bits (z.mem 145) ≤ keyWidth w d := by
  have fits := row_fit J
  have lay := layout a b c d T (rowWidth J) high
  obtain ⟨z,ret,move,pre,bounds,fr,out⟩ := placed ht high fits h live here
  exact ⟨update_run ht lay fits h,update_accesses ht lay fits h H s rfl live here,
    z,ret,ret.span.run,ret.pc,ret.live,pre,fr.mono (footprint_sub ..),bounds,
    move,move.bound.1,move.path.time.le.trans (Nat.add_le_add_left move.bound.2 _),
    out,out.cache.observe_eq,fun _ eq => out.cache.accurate eq⟩

/-- Map each reply into the lexicographic traversal. An arbitrary function
suffices because each identifier occurs exactly once. -/
def inOrder (f : Split.BlockId a b c T → Option (Coord T)) : List (Reply a b c T) :=
  (Split.schedule a b c T).map fun i => (i,f i)

theorem inOrder_blocks (f : Split.BlockId a b c T → Option (Coord T)) :
    (inOrder f).map Prod.fst = Split.schedule a b c T := by
  simp [inOrder, Function.comp_def]

theorem inOrder_missing (f : Split.BlockId a b c T → Option (Coord T)) :
    (∀ e ∈ inOrder f, e.2 = none) ↔ ∀ i, f i = none := by
  rw [inOrder,List.forall_mem_map]
  exact ⟨fun h i => h i (Split.mem_schedule i),fun h i _ => h i⟩

/-- The final tag identifies precisely the all-missing event. A genuine
zero triple is treated in exactly the same way as any other answer. -/
theorem execute_schedule (J : Split.IntInput a b c d) (ht : 0 < T) (high : High X Y Z)
    (f : Split.BlockId a b c T → Option (Coord T)) (empty : m 141 = 0) (limit : ℕ) :
    let S := J.search ht
    let xs := inOrder f
    let out := S.choose ((Split.schedule a b c T).map fun i => S.candidate i (f i))
    let W := window a b c d T X Y Z (rowWidth J)
    let bound := (Split.schedule a b c T).length * (14*d+45) + 6
    Visits W (limit+75) J X Y Z xs m (fun z k cost =>
      TripleAt out z.mem ∧ (z.mem 141 = 0 ↔ ∀ i, f i = none) ∧
      (z.mem 141 = 1 ↔ ∃ i, f i ≠ none) ∧
      (z.mem 141 = 0 → z.mem 142 = 0 ∧ z.mem 143 = 0 ∧ z.mem 144 = 0) ∧
      (z.mem 141 = 1 → z.mem 145 = J.cost out) ∧
      k = totalTicks J ht xs none ∧ k ≤ bound ∧
      cost ≤ unitBound (addrWidth a b c d T X Y Z limit) (rowWidth J) * bound) := by
  intro S xs out W bound
  apply visits ht (layout _ _ _ _ _ _ high) (row_fit J) xs (q := none) empty
  intro z k cost last eq bill
  have ans := answer ht xs last
  have count : xs.length = (Split.schedule a b c T).length := List.length_map _
  have fuel : k ≤ bound := by
    rw [eq]
    exact (total_bound J ht xs none).trans (by rw [count])
  have chosen : S.choose (xs.map (liftReply S)) = out := by
    rw [show xs = inOrder f from rfl,inOrder,List.map_map]
    rfl
  have triple := ans.triple
  have key := ans.key
  rw [chosen] at triple key
  have found : z.mem 141 = 1 ↔ ∃ i, f i ≠ none := by
    rw [last.found,Option.isSome_iff_ne_none,ne_eq,missing_iff,inOrder_missing]
    push Not
    rfl
  exact ⟨triple,ans.empty.trans (inOrder_missing f),found,ans.zero,key,eq,fuel,
    bill.trans (Nat.mul_le_mul (price_le ..).2 fuel)⟩

#print axioms observe
#print axioms inOrder
#print axioms execute
#print axioms execute_schedule

end CVPRelease.Incumbent
