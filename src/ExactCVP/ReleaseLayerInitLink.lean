import ExactCVP.ReleaseLayerInitPlaced

/-!
# The physical boundary with a consumer

The entry memory of the second fragment is the memory of the returned
CPU of the first. The larger frame still protects the seven header words,
the two input scalars, registers 116 through 119 and all three arrays.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image, run → execute

namespace CVPRelease.LayerInit

variable {a : Source} {m v : Mem} {c t k budget : ℕ} {P : Image} {s w z : CPU}
  {b d : Text} {F : Finset ℕ} {ready : Mem → Prop} {post : Mem → Mem → Prop}

theorem protected_sub {q : ℕ} (hq : protectedAt a q) :
    LayerJoin.protectedAt a.table q := by
  unfold protectedAt at hq
  unfold LayerJoin.protectedAt
  rcases hq with low | ptr | groups | reserved | src
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inr (.inr (.inr (.inr src)))

theorem keep_both (h : Valid a) (free : LayerJoin.Free a.table F)
    (fr : SameOutside (writes a ∪ F) m v) : Preserved a m v := by
  intro q hq
  apply fr
  rw [Finset.mem_union,not_or]
  exact ⟨h.excludes hq,free q (protected_sub hq)⟩

/-- The setup clock is exact, and k counts the actual consumer steps.
All three executions are in the same image with the same incoming time. -/
structure Linked (P : Image) (s : CPU) (a : Source) (c t : ℕ) (b d : Text)
    (budget : ℕ) (F : Finset ℕ) (ready : Mem → Prop) (post : Mem → Mem → Prop)
    (w z : CPU) (k : ℕ) : Prop where
  initial : Placed P s a c t b ready w
  continuation : At P w.pc (code d w.pc)
  consumer : Groups.Returned (a.window c t) (LayerJoin.limit s (.seq b d)) P w d budget F
    (post w.mem) z k
  returned : Groups.Returned (a.window c t) (LayerJoin.limit s (.seq b d)) P s (.seq b d)
    (ticks a.u+budget) (writes a ∪ F) (post w.mem) z (ticks a.u+k)
  sameRun : Runs (a.window c t) (.seq b d) s.mem (ticks a.u+budget) (writes a ∪ F)
    (fun v => v = z.mem ∧ ready w.mem ∧ post w.mem v)
  saved : ∀ j ≤ ticks a.u+k, ∀ y ∈ (execute P j s).support,
    SameOutside (writes a ∪ F) s.mem y.mem ∧ Preserved a s.mem y.mem ∧ Input a y.mem
  consumerPaid : RouteKeysRAM.Paid P w z k
  paid : RouteKeysRAM.Paid P s z (ticks a.u+k)

theorem link (h : Valid a) (input : Input a s.mem) (init : Placed P s a c t b ready w)
    (free : LayerJoin.Free a.table F)
    (tail : Runs (a.window c t) d w.mem budget F (post w.mem))
    (live : s.halted = false) (installed : At P s.pc (code (.seq b d) s.pc)) :
    ∃ z k, Linked P s a c t b d budget F ready post w z k := by
  obtain ⟨v,k,path,le,value,fr,pre⟩ := tail
  have atNext : At P w.pc (code d w.pc) := init.returned.pc.symm ▸ installed.second
  have on := init.returned.live
  obtain ⟨z,mem,pc,alive,spans⟩ := path w rfl
  subst v
  have nextPc : w.pc+(lowered d).size = LayerJoin.limit s (.seq b d) := by
    rw [init.returned.pc,Nat.add_assoc]
    rfl
  have suffix := spans P on atNext _ nextPc.le
  have both := LayerJoin.append init.trace.toExactRun (show Edge.ExactRun _ _ _ _ _ _ from
    ⟨path,fr,pre⟩)
  obtain ⟨y,_,_,_,all⟩ := both.steps s rfl
  have span := all P live installed (LayerJoin.limit s (.seq b d)) le_rfl
  have run := LayerJoin.follow init.returned.span.run suffix.run
  have eq : y = z := (PMF.mem_support_pure_iff _ _).mp (by rw [← run,span.run]; simp)
  subst y
  have allWrites := both.writes P s rfl live installed
  have total := Nat.add_le_add_left le (ticks a.u)
  refine ⟨z,k,init,atNext,⟨pc,alive on,suffix,le,
    suffix.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _),value,fr,pre,
    pre P w rfl on atNext⟩,
    ⟨pc.trans nextPc,alive on,span,total,
    span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ total) _),
    value,both.frame,both.writes,allWrites⟩,
    ⟨z.mem,_,both.steps,total,⟨rfl,init.returned.value,value⟩,both.frame,both.writes⟩,
    ?_,RouteKeysRAM.paid_of_run suffix.run (alive on),RouteKeysRAM.paid_of_run run (alive on)⟩
  intro j hj q hq
  have frame := allWrites.frame j hj q hq
  have keep := keep_both h free frame
  exact ⟨frame,keep,keep.input input⟩

/-- An explicit rate for setup plus the existing consumer. -/
def joinedRate (n j x l i g A : ℕ) :=
  LayerJoin.unitBound n j x l i g A * (26+LayerJoin.stepRate n j l)

theorem combined_steps {r : ℕ} (rows : a.u+1 ≤ r)
    (le : budget ≤ r*LayerJoin.stepRate a.n a.j a.table.pathBits) :
    ticks a.u+budget ≤ r*(26+LayerJoin.stepRate a.n a.j a.table.pathBits) := by
  rw [Nat.mul_add]
  exact Nat.add_le_add ((ticks_le a.u).trans (Nat.mul_le_mul_right _ rows)) le

theorem Linked.time {r : ℕ} (l : Linked P s a c t b d budget F ready post w z k)
    (lanes : t ≤ 4*a.u) (size : (lowered (.seq b d)).size < 512)
    (rows : a.u+1 ≤ r) (le : budget ≤ r*LayerJoin.stepRate a.n a.j a.table.pathBits) :
    z.time ≤ s.time + r * joinedRate a.n a.j a.table.coeffBits a.table.pathBits
      a.u.size (2*a.N).size (address a c s.pc) := by
  rw [joinedRate,Nat.mul_left_comm r]
  exact l.returned.time.trans (Nat.add_le_add_left
    (Nat.mul_le_mul (full_unit_le lanes size) (combined_steps rows le)) _)

theorem Linked.reserved (l : Linked P s a c t b d budget F ready post w z k)
    (j : ℕ) (hj : j ≤ ticks a.u+k) (y : CPU) (hy : y ∈ (execute P j s).support)
    (q : ℕ) (lo : 116 ≤ q) (hi : q < 120) : y.mem q = s.mem q :=
  (l.saved j hj y hy).2.1 q (.inr (.inr (.inr (.inl ⟨lo,hi⟩))))

end CVPRelease.LayerInit
