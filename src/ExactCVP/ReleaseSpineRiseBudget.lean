import ExactCVP.ReleaseSpineRiseLoop

/-! # Uniform time, word and sparse space bounds at arbitrary placement -/

namespace CVPRelease.SpineRise

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open PickScan (Fraction power)
open Spine (Frame plan)
open SpineRAM (top record actual Stored)
variable {n b i j d lo hi : ℕ} {u v w : Memory} {p q : Fraction} {W : Window}
  {sq : Fin n → ℚ} {s : ℚ} {f g : Frame n} {fs : List (Frame n)}
variable {k L T : ℕ} {entry z e : State} {P : Program} {x : Text}

open ScalarBounds (size_add size_mul)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

/-- The host may extend beyond L. Only the absolute end of the fragment
and the data pointer need to be included in the address budget. -/
def address (d n L : ℕ) := ScalarBounds.bits d + ScalarBounds.bits n + ScalarBounds.bits L + 16
def wordBound (n b A : ℕ) := 2*(width n b+A+2)+1
def timeBound (n b A T : ℕ) := ReverseRAM.charge A (width n b) T
def extraSpace (n b A : ℕ) := 20*(wordBound n b A + 10)

theorem address_eq (d n L : ℕ) : address d n L = d.size + n.size + L.size + 16 := by
  simp only [address, ScalarBounds.bits_eq_size]

theorem address_le (d n b L : ℕ) :
    addressBits (max (window d n b).hi L) ≤ address d n L := by
  have one : Nat.size 1 ≤ n.size+1 := (show Nat.size 1 ≤ 1 by decide).trans (by omega)
  have len := size_add (Nat.le_succ n.size) one
  have mul := size_mul (show Nat.size 6 ≤ 3 by decide) len
  have data := size_add (show d.size ≤ d.size+n.size+5 by omega)
    (mul.trans (by omega : 3+(n.size+1+1) ≤ d.size+n.size+5))
  have mx (a c B : ℕ) (ha : a.size ≤ B) (hc : c.size ≤ B) : (max a c).size ≤ B := by
    rcases le_total a c with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  rw [address_eq]
  exact mx _ _ _ (mx _ _ _ ((show Nat.size 257 ≤ 9 by decide).trans (by omega))
    (data.trans (by omega))) (by omega)

theorem env_le (d n b L : ℕ) :
    ((window d n b).env 0).width ≤ width n b + address d n L + 2 := by
  simp only [Window.env, Nat.max_zero]
  exact Nat.add_le_add_right (Nat.add_le_add_left
    ((Nat.size_le_size (le_max_left _ L)).trans (address_le ..)) _) _

theorem words_le (d n b L : ℕ) :
    2*((window d n b).env 0).width + 1 ≤ wordBound n b (address d n L) :=
  Nat.add_le_add_right (Nat.mul_le_mul_left 2 (env_le ..)) _

/-- Explicit polynomial after substituting the initial field bound.
B is the bit length of n, F the maximum cache and seed width, A the
address allowance. This is for the complete reader loop. -/
def polynomial (n B F A : ℕ) :=
  let r := B+2
  let g := 24*Nat.pow r 4
  let b := 3*F+n*(g+4*r+4)
  let w := 2*b+2*n+24*r+Nat.pow r 3+g+32
  (1+3*A+Nat.pow (w+A+3) 2)*((n+1)*(54+7*r+6*g+3)+3)

theorem polynomial_eq (n F A : ℕ) :
    timeBound n (SpineRAM.fieldBound n F) A (loopBound n) = polynomial n n.size F A := by
  simp only [timeBound, ReverseRAM.charge, width, SpineRAM.fieldBound, depthBound, lengthBound,
    ScalarBounds.bits_eq_size, loopBound, stepBound, polynomial]

structure Prefix (d n b L : ℕ) (entry z e : State) : Prop where
  live : e.halted = false
  pc : entry.pc ≤ e.pc ∧ e.pc ≤ z.pc
  clock : entry.time ≤ e.time ∧ e.time ≤ z.time
  frame : SameOutside writes entry.mem e.mem
  fixed : ∀ r, 257 ≤ r ∨ 140 ≤ r ∧ r ≤ 169 ∨ r = 205 → e.mem r = entry.mem r
  words : ∀ r, e.mem r = entry.mem r ∨ bits (e.mem r) ≤ wordBound n b (address d n L)
  spaceBound : space e.mem ≤ space entry.mem + extraSpace n b (address d n L)
  peak : e.peak ≤ max entry.peak (space entry.mem + extraSpace n b (address d n L))

/-- One deterministic segment, with the same state and instruction
witnesses for the exact time sum and all prefix and width statements. -/
structure Placed (d n b lo hi : ℕ) (x : Text) (P : Program) (entry z : State)
    (k T L : ℕ) : Prop where
  live : entry.halted = false
  site : At P entry.pc (fragment ctl (lowered x) entry.pc)
  limit : entry.pc+(lowered x).size ≤ L
  path : Path (window d n b) lo hi writes x entry.mem z.mem k
  exec : PickScan.Execution (window d n b) x writes P entry z k T L
  access : AtSteps P k entry (Inside lo hi)
  prices : SpineRAM.Metered P entry z k (address d n L) (wordBound n b (address d n L)) writes
  time : z.time ≤ entry.time + timeBound n b (address d n L) T
  localRun : FlagImage.Local P entry z (timeBound n b (address d n L) T)

/-- The exit state is uniform over all hosts containing the image at entry.pc. -/
theorem Path.place (path : Path (window d n b) lo hi writes x entry.mem v k)
    (ok : VarianceRAM.checked (CenterRAM.image x) = true) (size : (lowered x).size ≤ 256)
    (bound : k ≤ T) (live : entry.halted = false) :
    ∃ z, z.mem = v ∧ ∀ P, At P entry.pc (fragment ctl (lowered x) entry.pc) →
      ∀ L, entry.pc+(lowered x).size ≤ L → Placed d n b lo hi x P entry z k T L := by
  have runs : Runs (window d n b) x entry.mem T writes (fun m => m = v) :=
    ⟨v,k,path.steps,bound,rfl,path.frame,path.writes⟩
  have regs : ∀ r ∈ writes, r ≤ 256 := by intro r hr; rw [mem_writes] at hr; omega
  obtain ⟨z, t, eq, go⟩ := PickScan.placed ok (size.trans (room d n b).reg.le) regs runs live
  subst v
  refine ⟨z,rfl,fun P here L lim => ?_⟩
  have exec := go P here L lim
  rw [Attempt.steps_unique exec.path path.steps] at exec
  have test := path.watch P entry rfl live here L lim
  have addr := address_le d n b L
  have big : max (window d n b).hi L < 2^address d n L := Nat.size_le.mp addr
  have wide := words_le d n b L
  have guards : AtSteps P k entry
      (SpineRAM.jumpOK (address d n L) (wordBound n b (address d n L))) := by
    intro i lt v hv on op fetch r dest eq
    obtain ⟨toPC, width⟩ := (test i lt v hv on op fetch).2 r dest eq
    exact ⟨(toPC.trans (le_max_right ..)).trans_lt big, width.trans (by omega)⟩
  have data := exec.data
  rw [← exec.pc] at data
  have metered := SpineRAM.metered data exec.span.run exec.stores guards
    ((le_max_left ..).trans_lt big) wide
  have time : z.time ≤ entry.time + timeBound n b (address d n L) T :=
    exec.time.trans (Nat.add_le_add_left (ReverseRAM.charge_mono addr le_rfl) _)
  refine ⟨live,here,lim,path,exec,fun i lt v hv on op fetch => (test i lt v hv on op fetch).1,
    metered,time,⟨⟨k,?_,exec.span.run⟩,time,exec.live⟩⟩
  exact bound.trans (Nat.le_mul_of_pos_left _ (by omega))

theorem Placed.resources (h : Placed d n b lo hi x P entry z k T L)
    (hj : j ≤ k) (he : e ∈ (run P j entry).support) : Prefix d n b L entry z e := by
  have fr := h.exec.preserved hj he
  obtain ⟨words,sp,peak⟩ := h.exec.resources j hj e he
  have wide := words_le d n b L
  have extra : PickScan.extra writes.card ((window d n b).env 0).width ≤
      extraSpace n b (address d n L) := by
    rw [PickScan.extra, writes_card]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right wide _)
  have location : e.halted = false ∧ entry.pc ≤ e.pc ∧ e.pc ≤ z.pc := by
    rcases hj.eq_or_lt with eq | lt
    · rw [eq,h.exec.span.run,PMF.mem_support_pure_iff] at he
      subst e
      exact ⟨h.exec.live, by rw [h.exec.pc]; omega, le_rfl⟩
    obtain ⟨on,left,right⟩ := h.exec.inside lt he
    exact ⟨on,left,right.le⟩
  refine ⟨location.1,location.2,?_,fr,preserved fr,
    fun r => (words r).imp_right (fun e => e.trans wide),
    sp.trans (Nat.add_le_add_left extra _),
    peak.trans (max_le_max le_rfl (Nat.add_le_add_left extra _))⟩
  obtain ⟨q,op,tr,total,partialSum,_⟩ := h.prices
  rw [tr.path _ hj, PMF.mem_support_pure_iff] at he
  rw [he, partialSum _ hj, total]
  exact ⟨Nat.le_add_right .., Nat.add_le_add_left
    (Finset.sum_le_sum_of_subset (Finset.range_mono hj)) _⟩

theorem Placed.untouched (h : Placed d n b lo hi x P entry z k T L)
    {r : ℕ} (high : 257 ≤ r) (outside : r < lo ∨ hi ≤ r) : NextNorm.Untouched P entry k r := by
  intro i lt v hv on op get hit
  have := (h.access i lt v hv on op get).1 r hit high
  omega

#print axioms address
#print axioms polynomial
#print axioms polynomial_eq
#print axioms Path.place
#print axioms Placed.resources

end CVPRelease.SpineRise
