import ExactCVP.ReleaseDenomRAMEffects

/-! # The two passes' complete sequences of written addresses and values -/

namespace CVPRelease.DenomRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At fragment SameOutside)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget WritePrefix)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun)

variable {P : Program} {x y : State} {W : Window} {m u : Memory}
  {s dst l w : ℕ} {q : Fin l → Pair}

def addrEffects (s i : ℕ) : List Effect :=
  [some (21, ↑i), some (22, ↑(2*i)), some (22, ↑(s+2*i)), some (23, ↑(s+2*i+1))]

noncomputable def factorEffects (s : ℕ) (q : Fin l → Pair) (i : Fin l) : List Effect :=
  addrEffects s i.val ++ ([some (23, ↑(q i).den), some (220, ↑(suffix q i.val))] : List Effect)

def scaleEffects (s dst : ℕ) (q : Fin l → Pair) (i : Fin l) : List Effect :=
  addrEffects s i.val ++
    ([some (23, ↑(q i).den), some (22, (q i).num), some (23, ↑(product q / (q i).den)),
      some (22, scaled q i)] ++ [some (23, ↑(dst+i.val)), some (dst+i.val, scaled q i)])

noncomputable def firstEffects (s : ℕ) (q : Fin l → Pair) : List Effect :=
  ([some (20,1),some (21,↑l),some (220,1)] : List Effect) ++ loopEffects (factorEffects s q) l le_rfl

def secondEffects (s dst : ℕ) (q : Fin l → Pair) : List Effect :=
  ([some (21,↑l)] : List Effect) ++ loopEffects (scaleEffects s dst q) l le_rfl

noncomputable def journal (s dst : ℕ) (q : Fin l → Pair) : List Effect :=
  firstEffects s q ++ secondEffects s dst q

theorem firstEffects_length (s : ℕ) (q : Fin l → Pair) :
    (firstEffects s q).length = firstTicks l := by
  rw [firstEffects, List.length_append, loopEffects_length (j := 6) (fun _ => rfl)]
  rfl

theorem journal_length (s dst : ℕ) (q : Fin l → Pair) :
    (journal s dst q).length = ticks l := by
  rw [journal, List.length_append, firstEffects_length, secondEffects, List.length_append,
    loopEffects_length (j := 10) (fun _ => rfl)]
  rfl

theorem addr_recorded {k d : ℕ} (src : m 211 = (s : ℤ)) (live : Live m (k+1) d) :
    Recorded (block addrOps) m (addrEffects s k) := by
  apply Recorded.block_ops _ (by simp [addrOps, Named.Op.lower])
  simp [addrOps, addrEffects, effects, Named.Op.lower, eval, writeAddress, Finsupp.update_apply,
    src, live.one, live.count, two_mul]

theorem factor_recorded (lay : Layout W s dst l) (i : Fin l)
    (h : Multiplying s dst q (i.val+1) m) : Recorded factorBody m (factorEffects s q i) := by
  obtain ⟨a, path, live, ptr⟩ := addr_exact i lay h.input.src h.live
  have entry := h.input.keep lay ((path.enlarge addr_first).frame.mono Finset.subset_union_left)
  have put : Recorded (block factorOps) a [some (23, ↑(q i).den), some (220, ↑(suffix q i.val))] := by
    apply Recorded.block_ops _ (by simp [factorOps, Named.Op.lower])
    simp [factorOps, effects, Named.Op.lower, eval, writeAddress, Finsupp.update_apply,
      ptr.effective.2, entry.den i, live.acc, suffix_step q i]
  exact (addr_recorded h.input.src h.live).seq path rfl put

theorem scale_recorded (lay : Layout W s dst l) (i : Fin l)
    (h : Filling s dst q (i.val+1) m) (wide : payload q ≤ (W.env 0).width) :
    Recorded scaleBody m (scaleEffects s dst q i) := by
  obtain ⟨a, addr, live, ptr⟩ := addr_exact i lay h.input.src h.live
  have entry := h.input.keep lay ((addr.enlarge addr_second).frame.mono second_subset)
  obtain ⟨b, scale, next, value, _⟩ := scale_exact i lay entry live ptr wide
  have data : Recorded (block scaleOps) a
      [some (23, ↑(q i).den), some (22, (q i).num), some (23, ↑(product q / (q i).den)),
        some (22, scaled q i)] := by
    have ne : s+2*i.val ≠ 23 := by have := lay.srcLow; omega
    apply Recorded.block_ops _ (by simp [scaleOps, Named.Op.lower])
    simp [scaleOps, effects, Named.Op.lower, eval, writeAddress, Finsupp.update_apply,
      ptr.effective.1, ptr.effective.2, ne, entry.den i, entry.num i, live.acc,
      scaled, Int.natCast_ediv]
  have put : Recorded (block storeOps) b [some (23, ↑(dst+i.val)), some (dst+i.val, scaled q i)] := by
    have dest := (scale.frame 212 (by decide)).trans entry.dest
    have eff : ((dst : ℤ) + i.val).toNat = dst + i.val := by omega
    apply Recorded.block_ops _ (by simp [storeOps, Named.Op.lower])
    simp [storeOps, effects, Named.Op.lower, eval, writeAddress, Finsupp.update_apply,
      dest, next.count, value, eff]
  exact (addr_recorded h.input.src h.live).seq addr rfl (data.seq scale rfl put)

theorem pass1_recorded (lay : Layout W s dst l) (input : Ready s dst q m)
    (wide : payload q ≤ (W.env 0).width) : Recorded pass1 m (firstEffects s q) := by
  obtain ⟨a, init, start⟩ := Multiplying.start input lay
  have head : Recorded (block initOps) m [some (20,1),some (21,↑l),some (220,1)] := by
    apply Recorded.block_ops _ (by simp [initOps, Named.Op.lower])
    simp [initOps, effects, Named.Op.lower, eval, writeAddress, Finsupp.update_apply, input.count]
  exact head.seq init rfl (Recorded.countdown (reg := 21) (I := Multiplying s dst q)
    (f := factorEffects s q) (j := 6) (fun _ => rfl)
    (fun _ _ inv => inv.live.count) (fun _ _ inv => inv.control lay)
    (fun _ _ hk inv => inv.round lay wide hk)
    (fun i _ inv => factor_recorded lay i inv) start)

theorem pass2_recorded (lay : Layout W s dst l) (input : Multiplied s dst q m)
    (wide : payload q ≤ (W.env 0).width) : Recorded pass2 m (secondEffects s dst q) := by
  obtain ⟨a, reset, start⟩ := Filling.start input lay
  have head : Recorded (block resetOps) m [some (21,↑l)] := by
    apply Recorded.block_ops _ (by simp [resetOps, Named.Op.lower])
    simp [resetOps, effects, Named.Op.lower, eval, writeAddress, Finsupp.update_apply,
      input.input.count, input.live.one]
  exact head.seq reset rfl (Recorded.countdown (reg := 21) (I := Filling s dst q)
    (f := scaleEffects s dst q) (j := 10) (fun _ => rfl)
    (fun _ _ inv => inv.live.count) (fun _ _ inv => inv.control lay)
    (fun _ _ hk inv => inv.round lay wide hk)
    (fun i _ inv => scale_recorded lay i inv wide) start)

/-- Every tick is identified by a fetch, a write target or its absence,
a real one-step law, an exact memory update and an instruction charge. -/
theorem denom_recorded (lay : Layout W s dst l) (input : Ready s dst q m)
    (wide : payload q ≤ (W.env 0).width) : Recorded denomText m (journal s dst q) := by
  obtain ⟨a, path, done⟩ := pass1_exact lay input wide
  exact (pass1_recorded lay input wide).seq path (firstEffects_length ..)
    (pass2_recorded lay done wide)

#print axioms denom_recorded

end CVPRelease.DenomRAM
