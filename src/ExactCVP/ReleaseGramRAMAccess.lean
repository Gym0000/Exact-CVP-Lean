import ExactCVP.ReleaseGramRAMPlaced

/-!
# Exact access schedule at every reachable tick of the column programs

The logs are specifications of the opcode fetched in the host program.
They also record every transferred signed word, including zero stores.
-/

namespace CVPRelease.GramRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Column dot blend project)
open Edge (ExactRun Fits RowAt)
open LinftySVP.Algorithm renaming bits → ramBits, addressBits → addrBits, Memory → Mem,
  Program → Prog, State → RamState, run → ramRun
open LinftySVP.Algorithm.Structured.Op renaming eval → opEval, instruction → opInstruction,
  writeAddress → opWriteAddress
open Chunks (Access Follows indirect blockLog)
open Edge (Log Observed loopLog loopLog_length)

variable {W : Window} {s u : Mem} {p q r m w k : ℕ} {v x y : Column m} {d e l : ℤ}

def readLog (p q k : ℕ) (a b : ℤ) : Log :=
  [none, none, none, some (.read (p+k) a), some (.read (q+k) b)]

def dotRoundLog (p q : ℕ) (v x : Column m) (i : Fin m) : Log :=
  readLog p q i.val (v i) (x i) ++ [none, none]

def blendRoundLog (p r : ℕ) (d e l : ℤ) (v y : Column m) (i : Fin m) : Log :=
  readLog p r i.val (v i) (y i) ++
    [none, none, none, none, some (.write (r+i.val) (blend d e l (y i) (v i)))]

def dotLog (p q : ℕ) (v x : Column m) : Log :=
  [none, none, none] ++ loopLog (dotRoundLog p q v x) m le_rfl

def blendLog (p r : ℕ) (d e l : ℤ) (v y : Column m) : Log :=
  [none, none] ++ loopLog (blendRoundLog p r d e l v y) m le_rfl

def projectLog (p q r : ℕ) (d e : ℤ) (v x y : Column m) : Log :=
  dotLog p q v x ++ blendLog p r d e (dot v x) v y

theorem dotLog_length (p q : ℕ) (v x : Column m) : (dotLog p q v x).length = dotTicks m := by
  rw [dotLog, List.length_append, loopLog_length (ticks := 7) (fun _ => rfl)]
  rfl

theorem blendLog_length (p r : ℕ) (d e l : ℤ) (v y : Column m) :
    (blendLog p r d e l v y).length = blendTicks m := by
  rw [blendLog, List.length_append, loopLog_length (ticks := 10) (fun _ => rfl)]
  rfl

theorem projectLog_length (p q r : ℕ) (d e : ℤ) (v x y : Column m) :
    (projectLog p q r d e v x y).length = projectTicks m := by
  rw [projectLog, List.length_append, dotLog_length, blendLog_length]
  rfl

theorem fetch_accesses {a b : ℤ} (B : Fin 256) (hb : 24 < B.val) (i : Fin m)
    (lay : Edge.RowLayout W p q m) (pivot : s 211 = (p : ℤ)) (other : s B.val = (q : ℤ))
    (live : Counter s (i.val+1)) (va : s (p+i.val) = a) (vb : s (q+i.val) = b) :
    Observed (block (fetchOps B)) s (readLog p q i.val a b) := by
  apply Observed.ops _ (by simp [fetchOps, Named.Op.lower])
  obtain ⟨⟨lp, _⟩, ⟨lq, _⟩⟩ := lay.addresses i
  have ep : ((p : ℤ) + i.val).toNat = p + i.val := by omega
  have eq : ((q : ℤ) + i.val).toNat = q + i.val := by omega
  have p21 : p + i.val ≠ 21 := by omega
  have p22 : p + i.val ≠ 22 := by omega
  have p23 : p + i.val ≠ 23 := by omega
  have q21 : q + i.val ≠ 21 := by omega
  have q22 : q + i.val ≠ 22 := by omega
  have q23 : q + i.val ≠ 23 := by omega
  have b21 : B.val ≠ 21 := by omega
  have b22 : B.val ≠ 22 := by omega
  simp [fetchOps, blockLog, Named.Op.lower, opInstruction, opEval, indirect, readLog,
    Finsupp.update_apply, live.one, live.count, pivot, other, b21, b22,
    ep, eq, p21, p22, p23, q21, q22, q23, va, vb]

theorem dot_round_accesses (i : Fin m) (h : DotInv p q v x (i.val+1) s)
    (lay : DotLayout W p q m) (hv : Fits w v) (hx : Fits w x)
    (width : dotWidth w m ≤ (W.env 0).width) :
    Observed dotBody s (dotRoundLog p q v x i) := by
  have ww := (word_le_dot w m).trans width
  have log := fetch_accesses ⟨212, by decide⟩ (by decide) i lay.rows h.input.pivot
    h.input.original h.counter (h.input.vs i) (h.input.xs i)
  obtain ⟨a, read, _⟩ := fetch_exact ⟨212, by decide⟩ (by decide) i lay.rows
    h.input.pivot h.input.original h.counter (h.input.vs i) (h.input.xs i)
    ((hv i).trans ww) ((hx i).trans ww)
  have adds : Observed (block accumOps) a [none, none] :=
    Observed.ops _ (by simp [accumOps, Named.Op.lower]) rfl
  exact log.seq read rfl adds

theorem dot_accesses (lay : DotLayout W p q m) (input : DotInput p q v x s)
    (hv : Fits w v) (hx : Fits w x) (width : 2*w ≤ W.width) :
    Observed dotText s (dotLog p q v x) := by
  obtain ⟨a, init, counter, zero⟩ := dotInit_exact lay.rows.room lay.dim input.dim
  have start : DotInv p q v x m a :=
    ⟨input.keep lay init.frame, counter, zero.trans (tailDot_empty v x).symm⟩
  have first : Observed (block dotInit) s [none, none, none] :=
    Observed.ops _ (by simp [dotInit, startOps, Named.Op.lower]) rfl
  have wd := dot_fits lay.dim width
  exact first.seq init rfl (Observed.countdown (reg := 21) (I := DotInv p q v x)
    (f := dotRoundLog p q v x) (ticks := 7) (fun _ => rfl)
    (fun _ _ h => h.counter.count) (fun _ _ h => h.control lay)
    (fun _ _ hk h => h.round lay hv hx wd hk)
    (fun i _ h => dot_round_accesses i h lay hv hx wd) start)

#print axioms dot_accesses

theorem blend_round_accesses (i : Fin m) (h : BlendInv p q r d e l v x y (i.val+1) s)
    (lay : Layout W p q r m) (hv : Fits w v) (hy : Fits w y)
    (width : projectWidth w m ≤ (W.env 0).width) :
    Observed blendBody s (blendRoundLog p r d e l v y i) := by
  have ww := (word_le_dot w m).trans ((dot_le_project w m).trans width)
  have reads := fetch_accesses ⟨213, by decide⟩ (by decide) i lay.rows h.input.pivot
    h.input.residual h.counter (h.input.vs i) (h.old i)
  obtain ⟨a, read, regs⟩ := fetch_exact ⟨213, by decide⟩ (by decide) i lay.rows
    h.input.pivot h.input.residual h.counter (h.input.vs i) (h.old i)
    ((hv i).trans ww) ((hy i).trans ww)
  have input := h.input.keep lay (read.frame.mono scratch_sub)
  have value := (read.frame 220 (by rw [mem_scratch]; omega)).trans h.value
  have store : Observed (block blendOps) a
      [none, none, none, none, some (.write (r+i.val) (blend d e l (y i) (v i)))] := by
    apply Observed.ops _ (by simp [blendOps, Named.Op.lower])
    have eff : ((r : ℤ)+i.val).toNat = r+i.val := by omega
    simp [blendOps, blockLog, Named.Op.lower, opInstruction, opEval, indirect, blend,
      Finsupp.update_apply, regs.addr, regs.pivot, regs.other, eff, value, input.denom, input.scale]
  exact reads.seq read rfl store

theorem blend_accesses (lay : Layout W p q r m) (input : Input p q r d e v x y s)
    (value : s 220 = l) (hd : ramBits d ≤ w) (he : ramBits e ≤ dotWidth w m)
    (hl : ramBits l ≤ dotWidth w m) (hv : Fits w v) (hy : Fits w y)
    (width : 3*w ≤ W.width) :
    Observed blendText s (blendLog p r d e l v y) := by
  obtain ⟨a, init, start⟩ := blend_start lay input value
  have first : Observed (block startOps) s [none, none] :=
    Observed.ops _ (by simp [startOps, Named.Op.lower]) rfl
  have wd := project_fits lay.toDotLayout.dim width
  exact first.seq init rfl (Observed.countdown (reg := 21) (I := BlendInv p q r d e l v x y)
    (f := blendRoundLog p r d e l v y) (ticks := 10) (fun _ => rfl)
    (fun _ _ h => h.counter.count) (fun _ _ h => h.control lay)
    (fun _ _ hk h => h.round lay hd he hl hv hy wd hk)
    (fun i _ h => blend_round_accesses i h lay hv hy wd) start)

/-- In every live placement, all four loads and the store per index have
the indicated addresses and values. All other ticks are direct. -/
theorem project_accesses (lay : Layout W p q r m) (input : Input p q r d e v x y s)
    (hd : ramBits d ≤ w) (he : ramBits e ≤ dotWidth w m)
    (hv : Fits w v) (hx : Fits w x) (hy : Fits w y) (width : 3*w ≤ W.width) :
    Observed projectText s (projectLog p q r d e v x y) := by
  have first := dot_accesses lay.toDotLayout input.toDotInput hv hx (by omega)
  obtain ⟨a, path, post⟩ := dot_exact lay.toDotLayout input.toDotInput hv hx
    (dot_fits lay.toDotLayout.dim (by omega))
  exact first.seq path (dotLog_length ..) (blend_accesses lay (input.keep lay path.frame)
    post.value hd he (dot_bits hv hx) hv hy width)

#print axioms project_accesses

end CVPRelease.GramRAM
