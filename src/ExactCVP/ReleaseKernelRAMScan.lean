import ExactCVP.ReleaseKernelRAMSpec

/-! # The descending scan and its first-nonzero invariant -/

namespace CVPRelease.KernelRAM

open LinftySVP.Algorithm (Memory bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GDD.External.GFH (Residues)
open GDD.External.SD16 (firstNonzero firstNonzero_eq_none_iff firstNonzero_eq_some_iff)
open Edge (ExactRun)

variable {W : Window} {s u : Memory} {p q n P : ℕ} {z : Residues n P}

variable {a b : Text} {r : Fin 256} {k : ℕ} {E : Finset ℕ}

theorem branch_on (room : 256 < W.hi) (on : 0 < s r.val)
    (wide : bits (s r.val) ≤ (W.env 0).width) (h : ExactRun W a s u k E) :
    ExactRun W (.ifPos r a b) s u (1+k) E := by
  have t := Build.Trace.ifPos (r := r) (b := b) on room wide
    (show Build.Trace W E a s u k from ⟨h.steps, h.frame, h.writes⟩)
  exact ⟨t.steps, t.frame, t.writes⟩

theorem branch_off (room : 256 < W.hi) (off : ¬0 < s r.val)
    (wide : bits (s r.val) ≤ (W.env 0).width) (ctrl : ctl ∈ E)
    (h : ExactRun W b s u k E) :
    ExactRun W (.ifPos r a b) s (u.update ctl 1) (1+k+2) E := by
  have t := Build.Trace.ifNonpos (r := r) (a := a) off room wide ctrl
    (show Build.Trace W E b s u k from ⟨h.steps, h.frame, h.writes⟩)
  exact ⟨t.steps, t.frame, t.writes⟩

theorem ctrl_scratch : ctl ∈ scratch := mem_scratch.mpr (.inr (.inr rfl))

/-- The suffix starting at k has either no nonzero, or a least nonzero j. -/
def Saved (z : Residues n P) (k : ℕ) (idx arg : ℤ) : Prop :=
  (idx = n ∧ arg = 1 ∧ ∀ i : Fin n, k ≤ i.val → z i = 0) ∨
    ∃ j : Fin n, k ≤ j.val ∧ idx = j.val ∧ arg = (z j).val ∧ z j ≠ 0 ∧
      ∀ i : Fin n, k ≤ i.val → i < j → z i = 0

theorem Saved.zero {idx arg : ℤ} (i : Fin n) (h : Saved z (i.val+1) idx arg)
    (hz : z i = 0) : Saved z i.val idx arg := by
  have extend (k : Fin n) (hk : i.val ≤ k.val) : i.val+1 ≤ k.val ∨ z k = 0 := by
    rcases eq_or_lt_of_le hk with eq | lt
    · exact .inr ((Fin.ext eq : i = k) ▸ hz)
    · exact .inl lt
  rcases h with ⟨a,b,c⟩ | ⟨j,hj,a,b,c,d⟩
  · exact .inl ⟨a,b,fun k hk => (extend k hk).elim (c k) id⟩
  · exact .inr ⟨j,by omega,a,b,c,fun k hk lt => (extend k hk).elim (fun h => d k h lt) id⟩

theorem Saved.done {idx arg : ℤ} (h : Saved z 0 idx arg) :
    idx = (choice z).1 ∧ arg = (choice z).2 := by
  rw [choice, Forced.firstIndex_eq z _ (fun i => ZMod.val_eq_zero (z i))]
  rcases h with ⟨hi, ha, hz⟩ | ⟨j, _, hi, ha, ne, hz⟩
  · rw [firstNonzero_eq_none_iff.mpr (show z = 0 from funext fun i => hz i (Nat.zero_le _))]
    exact ⟨hi,ha⟩
  · rw [firstNonzero_eq_some_iff.mpr (show z j ≠ 0 ∧ ∀ i < j, z i = 0 from
      ⟨ne, fun i => hz i (Nat.zero_le _)⟩)]
    exact ⟨hi,ha⟩

structure Cursor (p q : ℕ) (z : Residues n P) (k : ℕ) (s : Memory) : Prop where
  input : Input p q z s
  one : s 23 = 1
  count : s 22 = k
  second : s 21 = P
  first : Saved z k (s 227) (s 20)

theorem Cursor.stable (h : Cursor p q z k s) (l : Layout W p q n) :
    Cursor p q z k (s.update ctl 1) := by
  have e := (SameOutside.refl scratch s).update ctrl_scratch 1
  refine ⟨h.input.keep l (e.mono Finset.subset_union_left), ?_, ?_, ?_, ?_⟩ <;>
    simp [Finsupp.update_apply, show ctl = 256 from rfl, h.one, h.count, h.second, h.first]

theorem setup_exact (l : Layout W p q n) (h : Input p q z s) (hw : width P.size ≤ W.width) :
    ∃ u, ExactRun W (block setup) s u 5 scratch ∧ Cursor p q z n u := by
  have room := l.room
  have wn : addressBits n ≤ (W.env 0).width := address_word l.rank
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wp := modBits hw
  have safe : safeBlock W setup s := by
    simp [setup, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, h.rank, h.modulus]
    omega
  have wr : writesIn scratch setup s := by
    simp [setup, writesIn, Named.Op.lower, writeAddress, mem_scratch]
  refine ⟨_, ExactRun.ofBlock setup safe wr, h.keep l
    ((evalBlock_frame wr).mono Finset.subset_union_left), ?_, ?_, ?_, .inl ⟨?_,?_,?_⟩⟩
  all_goals first | (intro i hi; omega) | simp [setup, evalBlock, Named.Op.lower,
    eval, Finsupp.update_apply, h.rank, h.modulus]

theorem probe_exact (i : Fin n) (l : Layout W p q n) (h : Cursor p q z (i.val+1) s)
    (small : addressBits (z i).val ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block probe) s u 3 {22,24} ∧ u 22 = i.val ∧ u 24 = (z i).val := by
  have lo := l.srcHigh
  have hi := l.srcEnd
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wp : addressBits p ≤ (W.env 0).width := address_word (by omega)
  have wi : addressBits i.val ≤ (W.env 0).width := address_word (by omega)
  have ws : bits ((i.val : ℤ)+1) ≤ (W.env 0).width := by
    simpa only [Nat.cast_add, Nat.cast_one] using address_word (w := W) (i := i.val+1) (by omega)
  have wa : bits ((p : ℤ)+i.val) ≤ (W.env 0).width := by
    simpa only [Nat.cast_add] using address_word (w := W) (i := p+i.val) (by omega)
  have addrEq : ((p : ℤ)+i.val).toNat = p+i.val := by omega
  have safe : safeBlock W probe s := by
    simp (disch := omega) [probe, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      operands, memoryAddresses, Finsupp.update_apply, ite_eq_right, h.count, h.one,
      h.input.source, addrEq, h.input.data i]
    omega
  have wr : writesIn {22,24} probe s := by
    simp [probe, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock probe safe wr, ?_⟩
  simp (disch := omega) [probe, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    ite_eq_right, h.count, h.one, h.input.source, addrEq, h.input.data i]

theorem save_exact (i : Fin n) (l : Layout W p q n) (one : s 23 = 1) (count : s 22 = i.val)
    (read : s 24 = (z i).val) (old : Saved z (i.val+1) (s 227) (s 20))
    (small : addressBits (z i).val ≤ (W.env 0).width) :
    ∃ u, ExactRun W save s u 3 {20,227,256} ∧ Saved z i.val (u 227) (u 20) := by
  have room := l.room
  have wide : bits (s 24) ≤ (W.env 0).width := read ▸ small
  by_cases hz : z i = 0
  · have off : ¬0 < s 24 := by simp [read, hz]
    have skip : ExactRun W .skip s s 0 {20,227,256} :=
      ⟨Steps.skip W s, SameOutside.refl _ _, prefixIn_skip _ _⟩
    refine ⟨_, branch_off (r := 24) room off wide (by decide) skip, ?_⟩
    simpa [Finsupp.update_apply, show ctl = 256 from rfl] using old.zero i hz
  · have on : 0 < s 24 := by
      have ne := mt (ZMod.val_eq_zero (z i)).mp hz
      omega
    have wi : addressBits i.val ≤ (W.env 0).width := address_word (i.isLt.le.trans l.rank)
    have wo : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
    have safe : safeBlock W remember s := by
      simp [remember, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
        memoryAddresses, Finsupp.update_apply, one, count]
      omega
    have wr : writesIn {20,227,256} remember s := by
      simp [remember, writesIn, Named.Op.lower, writeAddress]
    refine ⟨_, branch_on (r := 24) room on wide (ExactRun.ofBlock remember safe wr),
      .inr ⟨i, le_rfl, ?_, ?_, hz, fun k hk lt => False.elim (by omega)⟩⟩ <;>
      simp [remember, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, one, count, read]



variable [NeZero P]

theorem scan_step (i : Fin n) (l : Layout W p q n) (hw : width P.size ≤ W.width)
    (h : Cursor p q z (i.val+1) s) :
    ∃ u, ExactRun W scanBody s u 6 scratch ∧ Cursor p q z i.val u := by
  have sm : addressBits (z i).val ≤ (W.env 0).width :=
    (Nat.size_le_size (ZMod.val_lt (z i)).le).trans (modBits hw)
  obtain ⟨v, path, count, read⟩ := probe_exact i l h sm
  have one := (path.frame 23 (by decide)).trans h.one
  have old : Saved z (i.val+1) (v 227) (v 20) := by
    rw [path.frame 227 (by decide), path.frame 20 (by decide)]
    exact h.first
  obtain ⟨u, test, first⟩ := save_exact i l one count read old sm
  have both := (path.enlarge (F := scratch) (by intro a ha; simp at ha; rw [mem_scratch]; omega)).seq
    (test.enlarge (by intro a ha; simp at ha; rw [mem_scratch]; omega))
  exact ⟨u, both, h.input.keep l (both.frame.mono Finset.subset_union_left),
    (test.frame 23 (by decide)).trans one, (test.frame 22 (by decide)).trans count,
    (test.frame 21 (by decide)).trans ((path.frame 21 (by decide)).trans h.second), first⟩

theorem scan_exact (l : Layout W p q n) (h : Input p q z s) (hw : width P.size ≤ W.width) :
    ∃ u, ExactRun W scan s u (scanTicks n) scratch ∧ Cursor p q z 0 u := by
  obtain ⟨v, init, start⟩ := setup_exact l h hw
  obtain ⟨u, body, done, _⟩ := ExactRun.countdown (r := 22) (I := Cursor p q z)
    l.room ctrl_scratch l.rank (fun _ _ c => c.count) (fun _ _ c => c.stable l)
    (fun j _ hj => scan_step ⟨j,hj⟩ l hw) start
  exact ⟨u, init.seq body, done⟩

#print axioms scan_exact

end CVPRelease.KernelRAM
