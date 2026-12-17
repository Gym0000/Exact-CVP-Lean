module

public import RSA.RAM.Lib.Build.Instructions

/-! Static iteration and row-major writes at an arbitrary placement. -/

public section

namespace RSA.RAM.Lib.Build

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured LinftySVP.Layered.Main

/-- Assemble a static interval as a balanced sequence. The fuel bounds tree depth. -/
@[expose] def rangeText (f : ℕ → Text) (start : ℕ) : ℕ → ℕ → Text
  | 0, len => if len = 0 then .skip else f start
  | fuel + 1, len =>
    if len ≤ 1 then
      if len = 0 then .skip else f start
    else
      .seq (rangeText f start fuel (len / 2))
        (rangeText f (start + len / 2) fuel (len - len / 2))

@[expose] def tableText (n : ℕ) (f : ℕ → Text) (base : Fin 256) (offset : ℕ) : Text :=
  rangeText (fun i => .seq (f i) (writeText base (offset+i))) 0 n n

theorem range_clean (f : ℕ → Text) (h : ∀ i, RSA.Machine.Primitives.coinFree (lowered (f i)) = true)
    (fuel start len : ℕ) :
    RSA.Machine.Primitives.coinFree (lowered (rangeText f start fuel len)) = true := by
  induction fuel generalizing start len with
  | zero =>
    rw [rangeText]
    split
    · rfl
    · exact h start
  | succ f ih =>
    rw [rangeText]
    split
    · split
      · rfl
      · exact h start
    · exact clean_seq (ih ..) (ih ..)

theorem table_clean (n : ℕ) (f : ℕ → Text) (base : Fin 256) (offset : ℕ)
    (h : ∀ i, RSA.Machine.Primitives.coinFree (lowered (f i)) = true) :
    RSA.Machine.Primitives.coinFree (lowered (tableText n f base offset)) = true := by
  exact range_clean _ (fun i => clean_seq (h i) rfl) _ _ _

theorem range_run {w : Window} {E : Finset ℕ} {n budget : ℕ} {f : ℕ → Text}
    {inv : ℕ → Memory → Prop}
    (runStep : ∀ i < n, ∀ m, inv i m →
      ∃ u k, Trace w E (f i) m u k ∧ k ≤ budget ∧ inv (i+1) u)
    (fuel start len : ℕ) (size : len ≤ fuel+1) (fits : start+len ≤ n)
    (m : Memory) (init : inv start m) :
    ∃ u k, Trace w E (rangeText f start fuel len) m u k ∧ k ≤ len*budget ∧ inv (start+len) u := by
  induction fuel generalizing start len m with
  | zero =>
    rw [rangeText]
    by_cases hz : len = 0
    · subst len
      exact ⟨m, 0, Trace.skip .., by simp, by simpa using init⟩
    · have : len = 1 := by omega
      subst len
      simpa using runStep start (by omega) m init
  | succ fuel ih =>
    rw [rangeText]
    split
    next small =>
      by_cases hz : len = 0
      · subst len
        exact ⟨m, 0, Trace.skip .., by simp, by simpa using init⟩
      · have : len = 1 := by omega
        subst len
        simpa using runStep start (by omega) m init
    next large =>
      have first : len / 2 ≤ fuel+1 := by omega
      have second : len - len / 2 ≤ fuel+1 := by omega
      obtain ⟨u, k, a, hk, hu⟩ := ih start (len/2) first (by omega) m init
      obtain ⟨v, l, b, hl, hv⟩ := ih (start+len/2) (len-len/2) second (by omega) u hu
      have count : k+l ≤ len*budget :=
        (Nat.add_le_add hk hl).trans_eq (by rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)])
      exact ⟨v, k+l, a.seq b, count, by rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)] at hv⟩

theorem mem_rg {p n a : ℕ} : a ∈ rg p n ↔ p ≤ a ∧ a < p+n := Finset.mem_Ico

theorem apart_out {p n q l : ℕ} (h : apart p n q l) {i : ℕ} (hi : i < n) :
    p+i ∉ rg q l := by
  rw [mem_rg]
  unfold apart at h
  omega

theorem temp_out {p i : ℕ} (h : 257 < p) : p+i ∉ temps :=
  fun hit => by have := temp_lt hit; omega

theorem reg_out {p n : ℕ} (h : 257 < p) (r : Fin 256) : r.val ∉ rg p n := by
  have := r.isLt
  rw [mem_rg]
  omega

theorem reg_out_temps (r : Fin 256) (h : 200 ≤ r.val) : r.val ∉ temps := by
  have := r.isLt
  simp only [temps, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]
  omega

/-- Emit a static list of words. The generator may use its own work area, and
the proof keeps every previously emitted cell at its exact value. -/
theorem table_run {w : Window} {m : Memory} {work : Finset ℕ} {p offset budget : ℕ}
    {f : ℕ → Text} {ys : List ℤ} {base : Fin 256} {inv : Memory → Prop}
    (hw : ctl < w.hi) (top : p+offset+ys.length ≤ w.hi) (ha : addrReg.val ∈ work)
    (distinct : base.val ≠ addrReg.val) (ptr : ∀ u, inv u → u base.val = (p : ℤ))
    (away : ∀ j < ys.length, p+(offset+j) ∉ work)
    (stable : ∀ {u v}, SameOutside (work ∪ rg (p+offset) ys.length) u v → inv u → inv v)
    (gen : ∀ (i : ℕ) (hi : i < ys.length) (u : Memory), inv u →
      (∀ (j : ℕ) (hj : j < ys.length), j < i → u (p+(offset+j)) = ys[j]) →
      ∃ v k, Trace w work (f i) u v k ∧ k ≤ budget ∧ v valueReg.val = ys[i] ∧
        bits ys[i] ≤ (w.env 0).width)
    (init : inv m) :
    ∃ u k, Trace w (work ∪ rg (p+offset) ys.length) (tableText ys.length f base offset) m u k ∧
      k ≤ ys.length*(budget+3) ∧ WordsAt u (p+offset) ys ∧ inv u := by
  let E := work ∪ rg (p+offset) ys.length
  let I := fun i u => inv u ∧ ∀ (j : ℕ) (hj : j < ys.length), j < i →
    u (p+(offset+j)) = ys[j]
  have incl : work ⊆ E := Finset.subset_union_left
  have stage : ∀ i < ys.length, ∀ u, I i u →
      ∃ v k, Trace w E (.seq (f i) (writeText base (offset+i))) u v k ∧
        k ≤ budget+3 ∧ I (i+1) v := by
    intro i hi u hu
    obtain ⟨v, k, code, hk, value, wide⟩ := gen i hi u hu.1 hu.2
    have regular := stable (code.frame.mono incl) hu.1
    have hit : p+(offset+i) ∈ E :=
      Finset.mem_union_right _ (mem_rg.mpr (by omega))
    let z := (v.update addrReg.val ((p+(offset+i) : ℕ) : ℤ)).update
      (p+(offset+i)) (v valueReg.val)
    have store : Trace w E (writeText base (offset+i)) v z 3 :=
      write_run base p (offset+i) hw (incl ha) hit distinct (ptr v regular)
        (by omega) (by rw [value]; exact wide)
    refine ⟨z, k+3, (code.mono incl).seq store, by omega, stable store.frame regular, ?_⟩
    intro j hj hji
    by_cases eq : j = i
    · subst j
      simpa [z] using value
    · have ne : p+(offset+j) ≠ p+(offset+i) := by omega
      have nea : p+(offset+j) ≠ addrReg.val := fun h => away j hj (h ▸ ha)
      simpa only [z, Finsupp.update_apply, ite_eq_right ne, ite_eq_right nea, code.frame _ (away j hj)] using
        hu.2 j hj (by omega)
  obtain ⟨u, k, exec, hk, post⟩ := range_run (n := ys.length) stage ys.length 0 ys.length
    (Nat.le_succ _) (by omega) m ⟨init, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  refine ⟨u, k, exec, hk, ?_, post.1⟩
  intro i
  simpa only [Nat.add_assoc, List.get_eq_getElem] using post.2 i.val i.isLt (by simpa using i.isLt)

structure Room (w : Window) (p d t ni no cap : ℕ) : Prop where
  srcLow : 257 < p
  dstLow : 257 < d
  tmpLow : 257 < t
  srcTop : p+ni ≤ w.hi
  dstTop : d+no ≤ w.hi
  tmpTop : t+cap ≤ w.hi
  srcDst : apart p ni d no
  srcTmp : apart p ni t cap
  dstTmp : apart d no t cap

theorem Room.control {w p d t ni no cap} (h : Room w p d t ni no cap) : ctl < w.hi := by
  have := h.dstTop
  have := h.dstLow
  change 256 < w.hi
  omega

@[expose] def Placed (m : Memory) (p d t : ℕ) : Prop :=
  m srcReg.val = (p : ℤ) ∧ m dstReg.val = (d : ℤ) ∧ m tmpReg.val = (t : ℤ)

theorem placed_of_ptrs {m : Memory} {p d t : ℕ} (h : PtrsAt m [p,d,t]) : Placed m p d t :=
  ⟨h ⟨0, by simp⟩, h ⟨1, by simp⟩, h ⟨2, by simp⟩⟩

theorem placed_frame {m u : Memory} {E : Finset ℕ} {p d t : ℕ}
    (h : SameOutside E m u) (keep : ∀ r : Fin 256, 200 ≤ r.val → r.val ∉ E)
    (hp : Placed m p d t) : Placed u p d t := by
  rcases hp with ⟨hs, hd, ht⟩
  exact ⟨(h _ (keep srcReg (by decide))).trans hs, (h _ (keep dstReg (by decide))).trans hd,
    (h _ (keep tmpReg (by decide))).trans ht⟩

theorem words_frame {m u : Memory} {E : Finset ℕ} {p : ℕ} {xs : List ℤ}
    (h : SameOutside E m u) (keep : ∀ j < xs.length, p+j ∉ E) (words : WordsAt m p xs) :
    WordsAt u p xs := fun j => (h _ (keep j.val j.isLt)).trans (words j)

theorem single_local {α : Type} {input output : α → List ℤ} {meter : α → ℕ}
    {text : Text} {kt kw cap : ℕ}
    (body : ∀ (x : α) (w : Window) (p d t : ℕ) (m : Memory),
      Room w p d t (input x).length (output x).length cap →
      kw * (meter x + 1)^2 ≤ w.width → Placed m p d t → WordsAt m p (input x) →
      ∃ u k, Trace w (temps ∪ rg d (output x).length ∪ rg t cap) text m u k ∧
        k ≤ kt ∧ WordsAt u d (output x)) :
    ∀ x (src : List Buf) (d t : ℕ), src.map Buf.xs = [input x] →
      Local text src d t cap (output x) (kt*(zt x+1)) (kw*(meter x+1)^2) := by
  intro x src d t eq
  cases src with
  | nil => simp at eq
  | cons a rest =>
    cases rest with
    | cons r rs => simp at eq
    | nil =>
      obtain ⟨p,xs⟩ := a
      have hx : xs = input x := by simpa using eq
      subst xs
      intro _ dl tl dt reads w dh th rh width m ptr words
      obtain ⟨pl, pd, pt⟩ := reads ⟨p,input x⟩ (by simp)
      obtain ⟨u,k,trace,hk,out⟩ := body x w p d t m
        ⟨pl,dl,tl,rh ⟨p,input x⟩ (by simp),dh,th,pd,pt,dt⟩ width
        (placed_of_ptrs ptr) (words ⟨p,input x⟩ (by simp))
      exact ⟨u,k,trace.steps,by simpa [zt] using hk,out,trace.frame,trace.writes⟩

theorem room_keep_regs {w p d t ni no cap} (h : Room w p d t ni no cap)
    (r : Fin 256) (hr : 200 ≤ r.val) : r.val ∉ temps ∪ rg d no ∪ rg t cap := by
  simp only [Finset.mem_union, not_or]
  exact ⟨⟨reg_out_temps r hr, reg_out h.dstLow r⟩, reg_out h.tmpLow r⟩

theorem room_keep_source {w p d t ni no cap} (h : Room w p d t ni no cap)
    (j : ℕ) (hj : j < ni) : p+j ∉ temps ∪ rg d no ∪ rg t cap := by
  simp only [Finset.mem_union, not_or]
  exact ⟨⟨temp_out h.srcLow, apart_out h.srcDst hj⟩, apart_out h.srcTmp hj⟩

theorem output_frame {w p d t ni no cap} (h : Room w p d t ni no cap)
    {m u : Memory} {xs : List ℤ} (hlen : xs.length = ni)
    (eq : SameOutside (temps ∪ rg d no ∪ rg t cap) m u) :
    Placed m p d t ∧ WordsAt m p xs → Placed u p d t ∧ WordsAt u p xs :=
  fun hm => ⟨placed_frame eq (room_keep_regs h) hm.1,
    words_frame eq (by rw [hlen]; exact room_keep_source h) hm.2⟩

theorem square_allowance {w : Window} {k S : ℕ} (h : k*(S+1)^2 ≤ w.width) :
    k*(S+1) ≤ w.width := by
  apply (Nat.mul_le_mul_left k _).trans h
  rw [pow_two]
  exact Nat.le_mul_of_pos_right _ (by omega)

end RSA.RAM.Lib.Build
