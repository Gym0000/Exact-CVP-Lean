import ExactCVP.ReleaseShearRAMWords

/-!
# Real instruction costs and placement-independent bounds on changed words

We compare two price traces, one in the supplied caller and one in the
unpadded fragment. Their PCs differ by the relocation base, and all the
memories agree. The caller still pays for the actual relocated jumps.
-/

namespace CVPRelease.ShearRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm (Instr init deterministicState bits_add_bound bits_sub_bound
  bits_mul_bound bits_emod_bound)
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open GaussRAM (PriceTrace relocate Aligned)
open CenterRAM (image consumed)

open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
variable {P : Program} {s z : State} {k a : ℕ} {W : Window} {t : Text}
  {q : ℕ → State} {op : ℕ → Instr}

/-- Relocation preserves data including indirect addresses and both
endpoints of every executed branch. -/
theorem align {Q : Program} {x y : State} {v : ℕ → State} {ins : ℕ → Instr}
    (code : At P s.pc (Q.map (relocate s.pc)))
    (left : PriceTrace Q x y k v ins) (right : PriceTrace P s z k q op)
    (start : Aligned s.pc x s) :
    (∀ j ≤ k, Aligned s.pc (v j) (q j)) ∧
    ∀ j < k, op j = relocate s.pc (ins j) := by
  have one (j : ℕ) (hj : j < k) (atJ : Aligned s.pc (v j) (q j)) :
      op j = relocate s.pc (ins j) := by
    have get := (CenterRAM.relocated code (left.fetch j hj)).1
    rw [← atJ.pc] at get
    exact Option.some.inj ((right.fetch j hj).symm.trans get)
  have all (j : ℕ) (hj : j ≤ k) : Aligned s.pc (v j) (q j) := by
    induction j with
    | zero => rw [left.start,right.start]; exact start
    | succ j ih =>
      have prev := ih (by omega)
      rw [left.next j hj,right.next j hj,one j hj prev]
      exact prev.advance _
  exact ⟨all,fun j hj => one j hj (all j hj.le)⟩

structure DataBound (W : Window) (P : Program) (s : State) (k : ℕ) : Prop where
  operands : PrefixBounds P s k W.hi (W.env 0).width
  changed : ∀ j ≤ k, ∀ u ∈ (run P j s).support, ∀ r,
    u.mem r = s.mem r ∨ bits (u.mem r) ≤ 2*(W.env 0).width+1

theorem data_bound (clean : coinFree (lowered t) = true)
    (limit : (lowered t).size ≤ W.hi) (first : 0 < a)
    (ok : flow a (lowered t).size 0 (image t) = true)
    (path : Steps W t s.mem z.mem k) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered t) s.pc))
    (tr : PriceTrace P s z k q op) : DataBound W P s k := by
  obtain ⟨y,_,pc,_,exec⟩ := path (init s.mem) rfl
  have sp := exec (image t) rfl (At.self _) (lowered t).size (Nat.zero_add _).le
  obtain ⟨v,ins,ref⟩ := WeighAll.trace_of_steps (s := init s.mem) clean path rfl
    (At.self _) sp.run
  have len : (image t).length = (lowered t).size :=
    LinftySVP.Algorithm.Structured.fragment_length ..
  have env : W.env (lowered t).size = W.env 0 := by
    simp only [Window.env,max_eq_left limit,Nat.max_zero]
  have localRun : LocalPath (image t) k a W.hi (W.env 0).width v ins := by
    refine ⟨by rw [ref.start]; rfl,?_,first,by rw [len]; exact ok,ref.fetch,ref.next,?_⟩
    · rw [ref.finish,pc,len]
      exact Nat.zero_add _
    · intro j hj
      have running : (v j).halted = false := by
        cases j with
        | zero => rw [ref.start]; rfl
        | succ j => rw [ref.next j (by omega)]; rfl
      have h := sp.prefix j hj _ (ref.support hj.le) running _ (ref.fetch j hj)
      rw [env] at h
      exact h
  rw [CenterRAM.image_at] at code
  obtain ⟨same,placed⟩ := align code ref tr ⟨rfl,rfl,rfl,live⟩
  constructor
  · intro j hj u hu _ i fetch
    rw [tr.path j hj.le] at hu
    obtain rfl : u = q j := (PMF.mem_support_pure_iff _ _).mp hu
    obtain rfl := Option.some.inj (fetch.symm.trans (tr.fetch j hj))
    rw [(same j hj.le).mem,placed j hj]
    exact GaussRAM.bounds_relocate _ (localRun.bound j hj)
  · intro j hj u hu r
    rw [tr.path j hj] at hu
    obtain rfl : u = q j := (PMF.mem_support_pure_iff _ _).mp hu
    rw [(same j hj).mem]
    have h := (localRun.small j hj).1 r
    rw [ref.start] at h
    exact h

/-- Sparse growth charges only changed cells, each with its address,
magnitude and sign. -/
theorem sparse {m u : Memory} {A D : ℕ} (E : Finset ℕ)
    (small : ∀ i, u i = m i ∨ i ∈ E ∧ addressBits i ≤ A ∧ bits (u i) ≤ D) :
    space u ≤ space m + E.card * (A+D+1) := by
  induction E using Finset.induction_on generalizing u with
  | empty =>
    have eq : u = m := by ext i; simpa using small i
    simp [eq]
  | @insert a E ha ih =>
    have less : space (u.update a (m a)) ≤ space m + E.card * (A+D+1) := by
      apply ih
      intro i
      by_cases eq : i = a
      · simp [eq]
      simpa [Finsupp.update_apply,eq] using small i
    rw [Finset.card_insert_of_notMem ha, Nat.succ_mul]
    rcases small a with same | ⟨_,addr,word⟩
    · rw [← same,Finsupp.update_self] at less
      omega
    · have add := LinftySVP.Algorithm.space_update_le (u.update a (m a)) a (u a)
      rw [Finsupp.update_idem,Finsupp.update_self] at add
      omega

def extra (W : Window) (cells : ℕ) :=
  cells * (addressBits W.hi + (2*(W.env 0).width+1) + 1)

theorem peak {E : Finset ℕ} {c : ℕ} (tr : PriceTrace P s z k q op) (h : DataBound W P s k)
    (wr : WritePrefix P s k E) (inside : ∀ i ∈ E, i < W.hi) (card : E.card ≤ c) :
    z.peak ≤ max s.peak (space s.mem + extra W c) ∧
    ∀ j ≤ k, ∀ u ∈ (run P j s).support, space u.mem ≤ space s.mem + extra W c := by
  have size (j : ℕ) (hj : j ≤ k) (u : State) (hu : u ∈ (run P j s).support) :
      space u.mem ≤ space s.mem + extra W c := by
    refine le_trans (sparse (A := addressBits W.hi) (D := 2*(W.env 0).width+1) E ?_)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ card) _)
    intro i
    by_cases hit : i ∈ E
    · rcases h.changed j hj u hu i with eq | word
      · exact .inl eq
      · exact .inr ⟨hit,Nat.size_le_size (inside i hit).le,word⟩
    · exact .inl (wr.frame j hj u hu i hit)
  refine ⟨?_,size⟩
  suffices ∀ j ≤ k, (q j).peak ≤ max s.peak (space s.mem + extra W c) by
    rw [← tr.finish]
    exact this k le_rfl
  intro j hj
  induction j with
  | zero => rw [tr.start]; exact le_max_left ..
  | succ j ih =>
    have current := size _ hj _ (tr.support hj)
    rw [tr.next j hj] at current ⊢
    exact max_le (ih (by omega)) (current.trans (le_max_right ..))

#print axioms data_bound
#print axioms peak
end CVPRelease.ShearRAM
