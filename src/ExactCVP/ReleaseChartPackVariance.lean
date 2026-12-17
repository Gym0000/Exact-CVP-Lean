import ExactCVP.ReleaseChartPackFrame

/-! # A prefix frame for VarianceRAM that protects the caller's live registers -/

namespace CVPRelease.ChartPack

open LinftySVP.Algorithm (Memory bits addressBits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LevelReuse (Cache)
open Edge (ExactRun)

variable {d r c : ℕ} {a : Plan d r c} {C : Cache (15*d+r)} {W : Window}
    {s u : Memory}

open VarianceRAM
variable {H p j : ℕ} {x : Data c} {v : Bases} {m : Memory}

def bankArea := scratch ∪ rg 210 3
def scanArea (ptr k : ℕ) := bankArea ∪ rg ptr (2*k)
def varianceArea (ptr k : ℕ) := scanArea ptr k ∪ reserveWrites

theorem mem_scan {i ptr k : ℕ} : i ∈ scanArea ptr k ↔
    (20 ≤ i ∧ i ≤ 40) ∨ i = 256 ∨ (210 ≤ i ∧ i ≤ 212) ∨ (ptr ≤ i ∧ i < ptr+2*k) := by
  simp only [scanArea,bankArea,Finset.mem_union,mem_scratch,mem_rg]
  omega

theorem mem_variance {i ptr k : ℕ} : i ∈ varianceArea ptr k ↔
    (20 ≤ i ∧ i ≤ 40) ∨ i = 256 ∨ (210 ≤ i ∧ i ≤ 213) ∨ i = 254 ∨
      (ptr ≤ i ∧ i < ptr+2*k) := by
  simp only [varianceArea,reserveWrites,Finset.mem_union,mem_scan,
    Finset.mem_insert,Finset.mem_singleton]
  omega

theorem save_frame {q : ℚ} (l : Layout W v c H p) (i : Fin c)
    (idx : s 211 = (i.val : ℤ)) (base : s 252 = (v.qs : ℤ))
    (num : s 20 = q.num) (den : s 21 = (q.den : ℤ)) (fit : ScalarBounds.ratBits q ≤ rawWidth H) :
    Runs W save s 9 (scratch ∪ rg (v.qs+2*i.val) 2) (Saved (v.qs+2*i.val) q) := by
  let dst := v.qs+2*i.val
  have high : 256 < dst := l.qsHigh.trans_le (Nat.le_add_right ..)
  have top : dst+1 < W.hi := l.pair i
  obtain ⟨hn,hd⟩ := ScalarBounds.ratBits_le.mp fit
  have wide : rawWidth H ≤ (W.env 0).width := (Nat.le_add_right ..).trans l.raw
  apply reframe (save_run l i idx base num den fit) (b':=5+(2+2)) (aux:=fun _ => True)
  have path := (dest_run l i idx base).seq (j:=2+2)
    (F:=({dst,20} ∪ {dst+1,23} : Finset ℕ)) (next:=fun _ => True) (by
      rintro u f ⟨a,b,z⟩
      have bn : bits (u 20) ≤ (W.env 0).width := by
        rw [f _ (by decide),num]
        exact hn.trans wide
      apply (putNum_run high (by omega) a z bn).seq
      intro w g _
      have keep (k : ℕ) (lo : 21 ≤ k) (hi : k ≤ 25) : w k = u k :=
        g _ (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega)
      have bd : bits (w 21) ≤ (W.env 0).width := by
        rw [keep _ (by decide) (by decide),f _ (by decide),den]
        exact hd.trans wide
      exact (putDen_run (by omega) top ((keep _ (by decide) (by decide)).trans b)
        ((keep _ (by decide) (by decide)).trans z) bd).result (fun _ _ _ => trivial))
  apply path.mono _ le_rfl (fun _ _ _ => trivial)
  intro k hk
  change k ∈ scratch ∪ rg dst 2
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,mem_scratch,mem_rg] at *
  omega

theorem round_frame (l : Layout W v c H p) (fit : x.fieldBits ≤ H)
    (hj : j < c) (h : Invariant x v H p m (j+1) s) :
    Runs W body s (bodyTicks H) (scanArea v.qs c) (Invariant x v H p m j) := by
  let i : Fin c := ⟨c-(j+1),by omega⟩
  have ix : i.val = c-(j+1) := rfl
  have prog : Progress x H i.val (j+1) s := h.prog
  apply reframe (round_run l fit hj h) (b':=bodyTicks H) (aux:=fun _ => True)
  have reduced := direct_runs (reduce_run l h.input fit i prog.index) (fun _ => rfl)
  have path := reduced.seq (j:=9+(measureTicks (rawWidth H)+3))
    (F:=(scratch ∪ rg (v.qs+2*i.val) 2) ∪ (countWrites ∪ advanceWrites))
    (next:=fun _ => True) (by
      rintro u f ⟨num,den,small⟩
      apply (save_frame l i ((f _ (by decide)).trans prog.index)
        ((f _ (by decide)).trans h.input.dst) num den small).seq
      intro y g saved
      have keep (k : ℕ) (lo : 210 ≤ k) (hi : k ≤ 212) : y k = s k := by
        apply frame_union_trans f g
        have := l.qsHigh
        simp only [Finset.mem_union,mem_scratch,mem_rg]
        omega
      exact (tail_run l i (by omega)
        ⟨(keep _ (by decide) (by decide)).trans prog.index,
          (keep _ (by decide) (by decide)).trans prog.counter,
          (keep _ (by decide) (by decide)).trans prog.peak,prog.small⟩ saved small).result
        (fun _ _ _ => trivial))
  apply path.mono _ le_rfl (fun _ _ _ => trivial)
  intro k hk
  rw [mem_scan]
  simp only [countWrites,Setup.loopWrites,advanceWrites,Finset.mem_union,mem_rg,
    mem_scratch,Finset.mem_insert,Finset.mem_singleton] at hk
  omega

theorem scan_frame (l : Layout W v c H p) (h : VarianceRAM.Input x v p s)
    (fit : x.fieldBits ≤ H) :
    Runs W scan s (scanTicks c H) (scanArea v.qs c) (Scanned x v H) := by
  have init : Runs W (block initOps) s 3 (scanArea v.qs c) (Invariant x v H p s c) := by
    apply reframe (init_run l h) (b':=3) (aux:=fun _ => True)
    apply Runs.block initOps _ _ trivial
    · have room := l.room
      have bound := CenterRAM.addrWord l.cut
      simp [initOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
        Finsupp.update_apply,h.cut]
      omega
    · simp [initOps,writesIn,Named.Op.lower,writeAddress,mem_scan]
  apply init.seq_same
  intro u _ inv
  have loop : Runs W VarianceRAM.loop u (c*(bodyTicks H+3)+3) (scanArea v.qs c)
      (Invariant x v H p s 0) :=
    Runs.countdown (r:=r[210]) (body:=body) (I:=Invariant x v H p s)
      l.room (by rw [mem_scan]; exact .inr (.inl rfl)) l.cut inv
      (fun _ _ b => b.prog.counter) (fun _ _ b => b.transfer l.toSeparate)
      (fun _ _ hj b => round_frame l fit hj b)
  exact loop.result fun _ _ out => ⟨fun i => out.pairs i i.isLt,out.prog⟩

/-- The same 110 instructions with a smaller certified write set. -/
theorem variance_runs (l : Layout W v c H p) (h : VarianceRAM.Input x v p s)
    (fit : x.fieldBits ≤ H) :
    Runs W VarianceRAM.text s (ticks c H) (varianceArea v.qs c) (Output x v H p) := by
  apply reframe (VarianceRAM.runs l h fit) (b':=ticks c H) (aux:=fun _ => True)
  apply (scan_frame l h fit).seq
  intro u f out
  have sub : scanArea v.qs c ⊆ writes v.qs c := by
    intro i
    rw [mem_scan,mem_writes]
    omega
  have src := h.frame l.toSeparate (f.mono sub)
  exact (reserve_run l.room l.word out.prog.small src.prec out.prog.peak src.cut).result
    (fun _ _ _ => trivial)

#print axioms variance_runs

end CVPRelease.ChartPack
