import ExactCVP.ReleaseBurstPayload

/-! One complete iteration, including the next guard. Each store advances
the pointer immediately. Only the final three words belong to this iteration. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Burst

variable {w : Window} {u p m B q k n : ℕ} {right : Bool} {i j : Fin u}
variable {a v : Memory} {row : Array (Fin u)} {xs : List (Fin u)}

open Slots (Access)

def stores (q : ℕ) : List Access :=
  [.write q,.other,.write (q+1),.other,.write (q+2),.other]

/-- Before the guard is recomputed, the only register changed by the
three stores and pointer increments is 205. -/
theorem emit_checked {hit : Chronology.Hit u}
    (high : 256 < q) (space : q+3 ≤ w.hi)
    (wa : hit.1.val.size ≤ (w.env 0).width)
    (wb : hit.2.1.val.size ≤ (w.env 0).width)
    (wc : hit.2.2.val.size ≤ (w.env 0).width)
    (trigger : a 202 = (hit.1.val : ℤ)) (left : a 25 = (hit.2.1.val : ℤ))
    (rightID : a 23 = (hit.2.2.val : ℤ)) (ptr : a 205 = (q : ℤ)) (unit : a 22 = 1) :
    Checked w emit a (stores q) (insert 205 (rg q 3))
      (fun v => WordsAt v q (words hit) ∧ v 205 = ((q+3 : ℕ) : ℤ)) := by
  have sub (x : ℕ) (lo : q ≤ x) (hi : x < q+3) :
      ({205,x} : Finset ℕ) ⊆ insert 205 (rg q 3) := by
    simp [Finset.insert_subset_iff, lo, hi]
  refine (put_checked (r := r[202]) (by simp [LocalReg]) high (by omega) wa trigger ptr unit).seq
    [.write (q+1),.other,.write (q+2),.other] (sub _ le_rfl (by omega)) ?_
  rintro b fb ⟨first,ptr₁⟩
  have keep₁ (x : ℕ) (lo : x < 205) : b x = a x :=
    fb x (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
  have unit₁ := (keep₁ 22 (by decide)).trans unit
  have left₁ := (keep₁ 25 (by decide)).trans left
  refine (put_checked (r := r[25]) (by simp [LocalReg]) (by omega) (by omega) wb left₁ ptr₁ unit₁).seq
    [.write (q+2),.other] (sub _ (by omega) (by omega)) ?_
  rintro c fc ⟨second,ptr₂⟩
  have keep₂ (x : ℕ) (lo : x < 205) : c x = b x :=
    fc x (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
  have unit₂ := (keep₂ 22 (by decide)).trans unit₁
  have right₂ := (keep₂ 23 (by decide)).trans ((keep₁ 23 (by decide)).trans rightID)
  refine (put_checked (r := r[23]) (by simp [LocalReg]) (by omega) (by omega) wc right₂ ptr₂ unit₂).mono
    (sub _ (by omega) (by omega)) ?_
  rintro d fd ⟨third,ptr₃⟩
  have h₁ : d q = (hit.1.val : ℤ) := by
    rw [fd _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      fc _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega), first]
  have h₂ : d (q+1) = (hit.2.1.val : ℤ) :=
    (fd _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)).trans second
  refine ⟨?_,ptr₃⟩
  simp only [words, wordsAt_cons]
  exact ⟨h₁,h₂,third,wordsAt_nil _ _⟩

theorem Ready.keep_aux (s : Ready p m i right B q k a) (fr : SameOutside (rg 23 3) a v) :
    Ready p m i right B q k v :=
  ⟨⟨⟨(fr _ (by simp)).trans s.base, (fr _ (by simp)).trans s.rows,
      (fr _ (by simp)).trans s.incoming, (fr _ (by simp)).trans s.side⟩,
    (fr _ (by simp)).trans s.quota, (fr _ (by simp)).trans s.ptr⟩,
    (fr _ (by simp)).trans s.count, (fr _ (by simp)).trans s.test, (fr _ (by simp)).trans s.unit⟩

theorem emit_refresh (lay : Layout w p m q (B+1)) (hk : k < m)
    (s : Ready p m i right (B+1) q k a)
    (wi : i.val.size ≤ (w.env 0).width) (wj : j.val.size ≤ (w.env 0).width)
    (left : a 25 = ((make right i j).2.1.val : ℤ))
    (rightID : a 23 = ((make right i j).2.2.val : ℤ)) :
    Checked w (.seq emit (.seq (block advance) (block testOps))) a
      (stores q ++ [.other,.other,.other,.other,.other]) (writes q 1)
      (fun v => Ready p m i right B (q+3) (k+1) v ∧ WordsAt v q (words (make right i j))) := by
  have high := lay.dst
  have bound := lay.dstEnd
  have wide : (make right i j).1.val.size ≤ (w.env 0).width ∧
      (make right i j).2.1.val.size ≤ (w.env 0).width ∧
      (make right i j).2.2.val.size ≤ (w.env 0).width := by
    cases right <;> simp [make, wi, wj]
  have trig : a 202 = ((make right i j).1.val : ℤ) := by cases right <;> exact s.incoming
  refine (emit_checked high (by omega) wide.1 wide.2.1 wide.2.2 trig left rightID s.ptr s.unit).seq
    [.other,.other,.other,.other,.other] ?_ ?_
  · intro x hx
    simp only [Finset.mem_insert, mem_rg] at hx
    rw [mem_writes, mem_regs]
    omega
  rintro b fr ⟨data,ptr⟩
  have fixed (x : ℕ) (low : x < 205) : b x = a x :=
    fr x (by simp only [Finset.mem_insert, mem_rg]; omega)
  have args : Args p m i right (B+1) (q+3) b :=
    ⟨⟨(fixed _ (by decide)).trans s.base, (fixed _ (by decide)).trans s.rows,
      (fixed _ (by decide)).trans s.incoming, (fixed _ (by decide)).trans s.side⟩,
      (fixed _ (by decide)).trans s.quota,ptr⟩
  refine (refresh_checked lay.room lay.rows lay.quota hk args
    ((fixed _ (by decide)).trans s.count) ((fixed _ (by decide)).trans s.unit)).mono ?_ ?_
  · simp [Finset.insert_subset_iff, mem_writes, mem_regs]
  intro c fc next
  refine ⟨next, wordsAt_frame data fc ?_⟩
  apply Finset.disjoint_left.mpr
  simp only [Finset.mem_insert, Finset.mem_singleton, mem_rg]
  intro x hx hz
  omega

theorem round_checked (lay : Layout w p m q (B+1)) (hk : k < m)
    (s : Ready p m i right (B+1) q k a)
    (wi : i.val.size ≤ (w.env 0).width) (wj : j.val.size ≤ (w.env 0).width)
    (id : a (p+k) = (j.val : ℤ)) :
    Checked w round a (rowTrace (p+k) q) (writes q 1)
      (fun v => Ready p m i right B (q+3) (k+1) v ∧ WordsAt v q (words (make right i j))) := by
  have bound := lay.srcEnd
  have sub : rg 23 3 ⊆ writes q 1 := by
    intro x hx
    rw [mem_rg] at hx
    rw [mem_writes, mem_regs]
    omega
  have single : ({23} : Finset ℕ) ⊆ rg 23 3 := by simp
  refine (fetch_checked lay.src (by omega) wj s.base s.count id).seq
    ([.other,.other,.other,.other] ++ (stores q ++ [.other,.other,.other,.other,.other]))
    (single.trans sub) ?_
  intro b fb loaded
  have t := s.keep_aux (fb.mono single)
  refine (orient_checked lay.room wi wj t.incoming t.side loaded).seq
    (stores q ++ [.other,.other,.other,.other,.other]) sub ?_
  rintro c fc ⟨left,rightID⟩
  exact emit_refresh lay hk (t.keep_aux fc) wi wj left rightID

end CVPRelease.Burst

