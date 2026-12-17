import ExactCVP.ReleaseRisePriceSupport

/-! # Signed scalar ports and moving addresses

The machine cost uses magnitude bits. Each exported word inequality
also pays one sign bit, including for zero and the negative raw seed.
-/

namespace CVPRelease.RisePrice

open RiseLoop
open LinftySVP.Algorithm (Memory State bits)
open ScalarBounds (signedBits size_add size_mul)
open SpineLaw (Table)

variable {m n b d j unit g : ℕ} {x : Input m n} {entry : State}
  {v : Memory} {xs : Table} {hj : j < x.frames.length}

def saved : List ℕ := [160,161,162,163,165,166,205,217,218]

/-- A common signed width for the fixed ports and the counted row length. -/
def wordBits (b : ℕ) := workBits b + 10*b + 12

theorem saved_le (w : Bounds x b) (md : Metadata x v)
    (cur : SpineRise.Cursor x.d n j v) (hj : j < x.frames.length) :
    ∀ i ∈ saved, signedBits (v i) ≤ b+1 := by
  have sm := (Setup.size_self m).trans w.ambient
  have sn := (Setup.size_self n).trans w.rank
  have count := (Nat.size_le_size (show j ≤ n by have := x.length; omega)).trans sn
  have ptr : (SpineRAM.top x.d j).size ≤ b := by
    refine (Nat.size_le_size (show SpineRAM.top x.d j ≤ x.firstFree from ?_)).trans w.first
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 6 hj.le) _
  simp only [saved,List.mem_cons,List.not_mem_nil,or_false]
  rintro i (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    rw [signed_eq] <;> apply Nat.succ_le_succ
  · rw [md.ambient]; exact sm
  · rw [md.rank]; exact sn
  · rw [md.columns]; exact w.columns
  · rw [md.denominator]; exact w.denominator
  · rw [md.records]; exact w.records
  · rw [md.cache]; exact w.cache
  · rw [cur.rank]; exact sn
  · rw [cur.ptr]; exact ptr
  · rw [cur.count]; exact count

theorem target_le (h : Start x entry) (r : SpineRise.Result x.d x.seed x.frames j hj v) :
    bits (v 177) ≤ 2*x.fieldBits + SpineRise.depthBound n + 1 ∧
    bits (v 178) ≤ 2*x.fieldBits + SpineRise.depthBound n + 1 ∧ bits (v 179) ≤ 1 := by
  cases j with
  | zero =>
    obtain ⟨num,den,flag⟩ := r.choice.original rfl
    rw [num,den,flag]
    exact ⟨Nat.zero_le _,Nat.zero_le _,by decide⟩
  | succ i =>
    have e := r.emit h.schedule
    rw [e.mode]
    exact ⟨e.width.num,e.width.den,by decide⟩

/-- The ten current ports, including the target formed from the preceding
actual pair. This works unchanged on return from the original-frame scan. -/
theorem current_le (h : Start x entry) (w : Bounds x b) (hf : x.fieldBits ≤ fields b)
    (r : SpineRise.Result x.d x.seed x.frames j hj v) :
    ∀ i, 170 ≤ i → i ≤ 179 → signedBits (v i) ≤ wordBits b := by
  have l := r.loaded
  have ctx := h.schedule.ctx hj
  have idx := SpineRise.index_le (h.schedule.index hj).2
  have raw := h.schedule.fields j hj
  have large := work_le w.rank hf
  unfold SpineRise.width at large
  rw [Nat.pow_eq] at large
  have start := (Setup.size_self _).trans ctx.bounded
  have cols := (Setup.size_self _).trans ctx.budget
  have cut := (Setup.size_self _).trans (x.frames[j].cut_le.trans ctx.budget)
  have index := (Setup.size_self _).trans idx
  obtain ⟨num,den,mode⟩ := target_le h r
  have flag : bits (v 175) ≤ 1 := by rw [l.flag]; split <;> decide
  have magn : ∀ i, 170 ≤ i → i ≤ 179 → bits (v i) ≤ workBits b := by
    intro i lo hi
    interval_cases i
    · rw [l.start,Setup.bits_nat]; omega
    · rw [l.num]; exact raw.num.trans (by omega)
    · rw [l.den]; exact raw.den.trans (by omega)
    · rw [l.index,Setup.bits_nat]; omega
    · rw [l.cut,Setup.bits_nat]; omega
    · omega
    · rw [l.cols,Setup.bits_nat]; omega
    · omega
    · omega
    · omega
  intro i lo hi
  rw [signed_eq,wordBits]
  have := magn i lo hi
  omega

theorem counter_le (w : Bounds x b) (bank : Bank x entry unit xs v)
    (sup : Supported x d j hj xs) :
    signedBits (v 168) ≤ 10*b+12 := by
  rw [bank.table.count,signed_eq,Setup.bits_nat]
  have := sup.count.trans (count_le ..)
  have := w.rank
  omega

/-- Width of any data address up to the moving frontier. The second
argument is the bit length of one increment. -/
def addrBits (b G : ℕ) := b+G+1

theorem address_size {f a : ℕ} (hf : f.size ≤ b) (hn : n ≤ b)
    (le : a ≤ f + n*g) : a.size ≤ addrBits b g.size :=
  (Nat.size_le_size le).trans (size_add (hf.trans (Nat.le_add_right ..))
    (size_mul ((Setup.size_self n).trans hn) le_rfl))

theorem cache_end (w : Bounds x b) : (x.a + CacheRAM.cells n).size ≤ 2*b+5 := by
  have sn := (Setup.size_self _).trans w.rank
  have sq := size_mul sn sn
  have three := size_mul (show Nat.size 3 ≤ 2 by decide) sn
  have sum := size_add (sq.trans (by omega : b+b ≤ 2*b+2))
    (three.trans (by omega : 2+b ≤ 2*b+2))
  have all := size_add sum ((show Nat.size 1 ≤ 1 by decide).trans (by omega))
  exact size_add (w.cache.trans (by omega)) all

/-- All fixed fields and both moving pointers. The data addresses cover
the complete physical payload and its exclusive upper endpoint. -/
structure Ports (b G : ℕ) (v : Memory) : Prop where
  kept : ∀ i ∈ saved, signedBits (v i) ≤ b+1
  current : ∀ i, 170 ≤ i → i ≤ 179 → signedBits (v i) ≤ wordBits b
  count : signedBits (v 168) ≤ 10*b+12
  cursor : signedBits (v 164) ≤ addrBits b G + 1
  table : signedBits (v 167) ≤ addrBits b G + 1
  addresses : ∀ a ≤ free v, a.size ≤ addrBits b G

theorem ports (h : Start x entry) (w : Bounds x b) (hf : x.fieldBits ≤ fields b)
    (r : SpineRise.Result x.d x.seed x.frames j hj v) (bank : Bank x entry unit xs v)
    (sup : Supported x d j hj xs) (le : free v ≤ x.firstFree + n*g) :
    Ports b g.size v := by
  have addr (a : ℕ) (ha : a ≤ free v) := address_size w.first w.rank (ha.trans le)
  refine ⟨saved_le w bank.metadata r.loaded.toCursor hj,current_le h w hf r,
    counter_le w bank sup,?_,?_,addr⟩
  · rw [bank.cursor,signed_eq,Setup.bits_nat]
    exact Nat.succ_le_succ (addr _ le_rfl)
  · rw [bank.table.addr,signed_eq,Setup.bits_nat]
    exact Nat.succ_le_succ (addr _ ((Nat.le_add_right ..).trans bank.table.fit))

theorem Ports.magnitudes {G : ℕ} (p : Ports b G v) :
    ∀ i, (160 ≤ i ∧ i ≤ 168) ∨ (170 ≤ i ∧ i ≤ 179) ∨ i = 205 ∨ i = 217 ∨ i = 218 →
      bits (v i) ≤ wordBits b + addrBits b G := by
  intro i hi
  have k : signedBits (v i) ≤ wordBits b + addrBits b G + 1 := by
    by_cases keep : i ∈ saved
    · have := p.kept _ keep
      unfold wordBits
      omega
    simp only [saved,List.mem_cons,List.not_mem_nil,or_false] at keep
    have split : i = 164 ∨ i = 167 ∨ i = 168 ∨ 170 ≤ i ∧ i ≤ 179 := by omega
    rcases split with rfl | rfl | rfl | range
    · exact p.cursor.trans (by omega)
    · exact p.table.trans (by omega)
    · exact p.count.trans (by unfold wordBits; omega)
    · exact (p.current i range.1 range.2).trans (by omega)
  rw [signed_eq] at k
  exact Nat.le_of_succ_le_succ k

#print axioms saved
#print axioms wordBits
#print axioms addrBits
#print axioms saved_le
#print axioms current_le
#print axioms address_size
#print axioms cache_end
#print axioms ports
#print axioms Ports.magnitudes
end CVPRelease.RisePrice
