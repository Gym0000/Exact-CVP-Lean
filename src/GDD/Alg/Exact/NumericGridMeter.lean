module

public import GDD.Alg.Exact.NumericLogNat
public import GDD.Alg.Exact.NumericExpGrid

/-! Once the log-weight estimate has been computed, keep it over the integer
bisection. Each visited midpoint is reduced by the metered Euclidean algorithm. -/
@[expose] public section
namespace GDD.Alg.Exact.Numeric

def useRat (q : Eval ℚ) (f : ℚ → Eval α) : Eval α :=
  let e := f q.out
  ⟨e.out,max q.bits e.bits,max q.slots (2+e.slots),q.ops+e.ops⟩

theorem useRat_bound {q : Eval ℚ} {f : ℚ → Eval α} {a b}
    (h : Fits q a) (k : Fits (f q.out) b) : Fits (useRat q f) (a+b+2) := by
  obtain ⟨_,_,_⟩ := h; obtain ⟨_,_,_⟩ := k
  simp only [useRat,Fits]; omega

def intLE (a b : ℤ) : Eval Bool :=
  let yes := decide (a ≤ b)
  ⟨yes,max a.natAbs.size (max b.natAbs.size yes.toNat.size),2,3⟩

theorem intLE_bound {a b : ℤ} {w : ℕ} (l : a.natAbs.size ≤ w) (r : b.natAbs.size ≤ w) :
    Fits (intLE a b) (w+3) := by
  have bit (q : Bool) : q.toNat.size ≤ 1 := by cases q <;> decide
  have := bit (decide (a ≤ b))
  simp only [intLE,Fits]; omega

def gridTrial (score : Frac) (t D : ℕ) (pos : 0 < D) (i : ℤ) : Eval Bool :=
  branch (intLE i 0) (fun _ => flag true) (fun _ =>
    branch (intLE D i) (fun _ => flag false) (fun _ =>
      useRat (canonical (read ⟨i,D,pos⟩)) (fun q => test false (logRatRun q (t+2)) (read score))))

theorem gridTrial_val (f : Approx) (a : ℕ) (score : Frac) (h : score.val = f (a+2)) (i : ℤ) :
    (gridTrial score a (2^(a+1)) (Nat.two_pow_pos _) i).out = gridTestA f a i := by
  by_cases l : i ≤ 0
  · simp [gridTrial,gridTestA,branch,intLE,l,flag]
  by_cases u : (2 : ℤ)^(a+1) ≤ i
  · simp [gridTrial,gridTestA,branch,intLE,l,u,flag]
  simp only [gridTrial,branch,intLE,l,decide_false,Bool.false_eq_true,ite_false,Nat.cast_pow,
    Nat.cast_ofNat,u,useRat,canonical_eq,read_val,gridTestA]
  apply Bool.eq_iff_iff.mpr
  rw [test_spec]; simp only [Bool.false_eq_true,ite_false,decide_eq_true_eq,logRatRun_val,read_val,h]
  simp [gridWord,Frac.val]

def trialCap (a w : ℕ) := ratLogCap (w+2) (a+2)+10*w+60

theorem gridTrial_bound {score : Frac} {w a D i} (pos : 0 < D)
    (h : score.width ≤ w) (hn : i.natAbs.size ≤ w) (hd : D.size ≤ w) :
    Fits (gridTrial score a D pos i) (trialCap a w) := by
  let dy : Frac := ⟨i,D,pos⟩
  have src := read_fits dy (w+2) (by change max i.natAbs.size D.size ≤ _; omega) (by omega)
  obtain ⟨canon,l,r⟩ := canonical_bound src
  have cmp := test_fits false (logRatRun_bound _ _ (a+2) l r)
    (read_fits score (w+2) (by omega) (by omega))
  have core := useRat_bound canon (f := fun q => test false (logRatRun q (a+2)) (read score)) cmp
  have left := intLE_bound (a := i) (b := 0) hn (Nat.zero_le _)
  have right := intLE_bound (a := (D : ℤ)) (b := i) (by simpa using hd) hn
  have inner := branch_fits right (t := fun _ => flag false) (f := fun _ =>
    useRat (canonical (read dy)) fun q => test false (logRatRun q (a+2)) (read score))
    (fun _ => (flag_fits false).mono (by omega)) (fun _ => core)
  exact (branch_fits left (t := fun _ => flag true) (f := fun _ => _) (fun _ =>
    (flag_fits true).mono (by omega)) (fun _ => inner)).mono (by unfold trialCap; omega)

def twoPower : ℕ → Eval ℕ
  | 0 => frame 0 ⟨1,1,1,1⟩
  | n+1 =>
    let p := twoPower n
    let y := 2*p.out
    frame (n+1) ⟨y,max p.bits (max 2 y.size),max 2 p.slots,p.ops+1⟩

theorem twoPower_spec (n : ℕ) :
    (twoPower n).out = 2^n ∧ Fits (twoPower n) (3*n+3) := by
  induction n with
  | zero => unfold twoPower Fits frame; decide
  | succ n ih =>
    obtain ⟨eq,wb,sl,op⟩ := ih
    simp only [twoPower,frame,eq,Fits,Nat.succ_ne_zero,ite_false,← pow_succ',Nat.size_pow]
    have := size_self (n+1)
    have e : 2*2^n = (2:ℕ)^(n+1) := (pow_succ' ..).symm
    simp only [e] at *
    simp only [true_and]
    omega

def gridWalk (s : Frac) (a D : ℕ) (pos : 0 < D) : ℕ → Eval (ℤ × ℤ)
  | 0 => frame 0 ⟨(0,D),D.size,2,2⟩
  | k+1 =>
    let prev := gridWalk s a D pos k
    let sum := prev.out.1+prev.out.2
    let mid := sum/2
    let cmp := gridTrial s a D pos mid
    let next := if cmp.out then (mid,prev.out.2) else (prev.out.1,mid)
    frame (k+1) ⟨next,max prev.bits (max 2 (max sum.natAbs.size (max mid.natAbs.size cmp.bits))),
      max prev.slots (3+cmp.slots),prev.ops+2+cmp.ops+2⟩

theorem gridWalk_val (f : Approx) (a : ℕ) (s : Frac) (hs : s.val = f (a+2)) (k : ℕ) :
    (gridWalk s a (2^(a+1)) (Nat.two_pow_pos _) k).out =
      (bisect (gridTestA f a) (0,2^(a+1)) k).endpoints := by
  induction k with
  | zero => simp [gridWalk,bisect]
  | succ k ih => simp only [gridWalk,frame_out,gridTrial_val f a s hs,ih,bisect,bisectStep,bisectMid]
                 rfl

def walkCap (a w k : ℕ) := (k+1)*(trialCap a w+w+a+15)

theorem gridWalk_bound (a : ℕ) (s : Frac) (w : ℕ) (hs : s.width ≤ w) (hw : a+3 ≤ w)
    (k : ℕ) (short : k ≤ a+1) :
    Fits (gridWalk s a (2^(a+1)) (Nat.two_pow_pos _) k) (walkCap a w k) := by
  induction k with
  | zero =>
    simp [gridWalk,frame,Fits,walkCap,Nat.size_pow]; omega
  | succ k ih =>
    let D := 2^(a+1)
    let e := gridWalk s a D (Nat.two_pow_pos _) k
    have hprev := ih (by omega)
    let f : Approx := fun _ => s.val
    have ev := gridWalk_val f a s rfl k
    have hm := bisect_mid_mem (gridTestA f a) (0,(2:ℤ)^(a+1)) k (by dsimp; positivity)
    rw [← ev] at hm
    have hx : 0 ≤ e.out.1 := hm.1
    have hy : e.out.1 ≤ bisectMid e.out := hm.2.1
    have hz : bisectMid e.out ≤ e.out.2 := hm.2.2.1
    have hd : e.out.2 ≤ (D:ℤ) := by simpa [D] using hm.2.2.2
    have small {z : ℤ} (lo : 0 ≤ z) (up : z ≤ (D:ℤ)) : z.natAbs.size ≤ w := by
      have le : z.natAbs ≤ D := by exact_mod_cast (Int.natAbs_of_nonneg lo).trans_le up
      exact (Nat.size_le_size le).trans (by simp [D,Nat.size_pow]; omega)
    have l := small hx (hy.trans (hz.trans hd))
    have r := small (hx.trans (hy.trans hz)) hd
    have m := small (hx.trans hy) (hz.trans hd)
    have cmp := gridTrial_bound (a := a) (i := bisectMid e.out) (Nat.two_pow_pos (a+1)) hs m
      (by rw [Nat.size_pow]; omega)
    have sum := add_size e.out.1 e.out.2
    have idx := size_self (k+1)
    obtain ⟨_,_,_⟩ := hprev; obtain ⟨_,_,_⟩ := cmp
    simp only [gridWalk,frame,Fits,Nat.succ_ne_zero,ite_false]
    unfold walkCap at *
    dsimp only [e,D,bisectMid] at *
    rw [show (k+1+1)*(trialCap a w+w+a+15) = (k+1)*(trialCap a w+w+a+15)+(trialCap a w+w+a+15) by ring]
    omega

def gridFromLog (a : ℕ) (score : Eval Frac) : Eval ℚ :=
  keep score fun s =>
    let p := twoPower (a+1)
    have pos : 0 < p.out := (twoPower_spec (a+1)).1.symm ▸ Nat.two_pow_pos _
    let walk := gridWalk s a p.out pos (a+1)
    let cert := canonical (read ⟨walk.out.1,p.out,pos⟩)
    ⟨cert.out,max (a+2).size (max p.bits (max walk.bits cert.bits)),
      max p.slots (max (2+walk.slots) (2+cert.slots)),p.ops+2+walk.ops+cert.ops⟩

theorem gridFromLog_val (f : Approx) (a : ℕ) (score : Eval Frac) (h : score.out.val = f (a+2)) :
    (gridFromLog a score).out = expGrid f a := by
  simp only [gridFromLog,keep,canonical_eq,read_val,(twoPower_spec _).1,gridWalk_val f a _ h,
    expGrid,gridIndex,gridWord]
  simp [Frac.val]

def gridCap (a w : ℕ) := walkCap a (w+a+4) (a+1) + 12*(w+a+4)+32

theorem gridFromLog_bound (a : ℕ) {s w} (hs : FitsQ s w) : Fits (gridFromLog a s) (gridCap a w) := by
  let W := w+a+4
  have walk := gridWalk_bound a s.out W (hs.2.trans (by dsimp [W]; omega)) (by dsimp [W]; omega) (a+1) le_rfl
  have ⟨p,pc⟩ := twoPower_spec (a+1)
  let v := (gridWalk s.out a (2^(a+1)) (Nat.two_pow_pos _) (a+1)).out.1
  have ve : v = gridIndex (fun _ => s.out.val) a :=
    congrArg Prod.fst (gridWalk_val (fun _ => s.out.val) a _ rfl (a+1))
  have ⟨lb,ub⟩ := gridIndex_range (fun _ => s.out.val) a
  rw [← ve] at lb ub
  have small : v.natAbs ≤ 2^(a+1) := by exact_mod_cast (Int.natAbs_of_nonneg lb).trans_le ub
  have nbits := Nat.size_le_size small
  rw [Nat.size_pow] at nbits
  let q : Frac := ⟨v,2^(a+1),Nat.two_pow_pos _⟩
  have raw := read_fits q (a+3) (by change max v.natAbs.size (2^(a+1)).size ≤ _; rw [Nat.size_pow]; omega) (by omega)
  have endcap := (canonical_bound raw).1
  obtain ⟨_,_,_⟩ := walk; obtain ⟨_,_,_⟩ := endcap; obtain ⟨_,_,_⟩ := pc
  obtain ⟨⟨_,_,_⟩,_⟩ := hs
  have := size_self (a+2)
  simp only [Fits,gridFromLog,keep,p,gridCap]
  dsimp only [q,v,W] at *
  omega

end GDD.Alg.Exact.Numeric
