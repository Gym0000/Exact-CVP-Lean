import ExactCVP.ReleaseExport
import ExactCVP.ReleaseBoolCall
import ExactCVP.ReleaseShortBits

/-!
# Vector-valued calls from a resident bit buffer

Two instructions compute the public output capacity from the input length.
The exporter checks only the length on a bad call. Its payload is untrusted
until a separate reader verifies the framing and the tags.
-/
namespace CVPRelease.VectorCall
open CVPRelease.Guest CVPRelease.Flow CVPRelease.Simulation
open scoped ENNReal

def setup : LinftySVP.Algorithm.Program := [.load 217 228, .mul 217 217 217]
def code (pc : ℕ) (G : LinftySVP.Algorithm.Program) : LinftySVP.Algorithm.Program :=
  setup ++ (Install.code (pc+2) ++ Export.linkedCode (pc+17) G)

theorem size (pc : ℕ) (G : LinftySVP.Algorithm.Program) : (code pc G).length = 48+16*G.length := by
  have first : (Install.code (pc+2)).length = 15 := rfl
  rw [code,List.length_append,List.length_append,first,Export.linked_length,
    show setup.length = 2 from rfl]
  omega

def setupPrice (p l : ℕ) :=
  (17 + LinftySVP.Algorithm.addressBits p + LinftySVP.Algorithm.addressBits l) + (25+(LinftySVP.Algorithm.addressBits l+1)*(LinftySVP.Algorithm.addressBits l+1))

def ticks (l T : ℕ) := (2+Install.ticks (l+1))+
  Export.linkedFuel (ShortBits.cap l) T (List.range (l+1))

def price (F p pc n l T : ℕ) :=
  setupPrice p l + 308*(l+1)*(1+LinftySVP.Algorithm.addressBits F+LinftySVP.Algorithm.addressBits (pc+2)) +
    Export.linkedBudget F (pc+17) n (ShortBits.cap l) T (List.range (l+1))

structure Start (F p out : ℕ) (s : LinftySVP.Algorithm.State) (x : List Bool) extends BoolCall.Start F p s x where
  dest : s.mem 216 = (out : ℤ)
  above : p+1+x.length ≤ out
  room : out+1+ShortBits.cap x.length ≤ F

variable {H G : LinftySVP.Algorithm.Program} {F p out T : ℕ} {s : LinftySVP.Algorithm.State} {x : List Bool}

theorem setup_run (pl : Placed H s.pc setup) (st : Start F p out s x) :
    ∃ u : LinftySVP.Algorithm.State, LinftySVP.Algorithm.run H 2 s = PMF.pure u ∧ u.pc = s.pc+2 ∧
      u.mem = s.mem.update 217 (ShortBits.cap x.length) ∧
      u.time = s.time + setupPrice p x.length ∧ Start F p out u x := by
  let v := LinftySVP.Algorithm.deterministicState s (.load 217 228)
  let u := LinftySVP.Algorithm.deterministicState v (.mul 217 217 217)
  have h0 : H[s.pc]? = some (.load 217 228) := pl 0 (by decide)
  have h1 : H[v.pc]? = some (.mul 217 217 217) := pl 1 (by decide)
  have path : LinftySVP.Algorithm.run H 2 s = PMF.pure u := by
    rw [show 2 = 1+1 from rfl, LinftySVP.Algorithm.run_add, LinftySVP.Algorithm.run_one,
      LinftySVP.Algorithm.step_deterministic _ _ _ st.live h0 (by simp) (by simp), PMF.pure_bind, LinftySVP.Algorithm.run_one]
    exact LinftySVP.Algorithm.step_deterministic H v _ rfl h1 (by simp) (by simp)
  have before : v.mem = s.mem.update 217 (↑x.length) := by
    change s.mem.update 217 (s.mem (s.mem 228).toNat) = _
    rw [st.ptr, Int.toNat_natCast, st.header]
  have mem : u.mem = s.mem.update 217 (ShortBits.cap x.length) := by
    change v.mem.update 217 (v.mem 217 * v.mem 217) = _
    simp [before,ShortBits.cap]
  have time : u.time = s.time + setupPrice p x.length := by
    change s.time + (17 + LinftySVP.Algorithm.bits (s.mem 228) + LinftySVP.Algorithm.bits (s.mem (s.mem 228).toNat)) +
      (25+(LinftySVP.Algorithm.bits (v.mem 217)+1)*(LinftySVP.Algorithm.bits (v.mem 217)+1)) = _
    rw [before, st.ptr, Int.toNat_natCast, st.header, Finsupp.update_apply, ite_eq_left rfl, Nat.add_assoc]
    rfl
  have same (a : ℕ) (ha : a ≠ 217) : u.mem a = s.mem a := by
    rw [mem, Finsupp.update_apply, ite_eq_right ha]
  have member : u ∈ (LinftySVP.Algorithm.run H 2 s).support := by rw [path, PMF.mem_support_pure_iff]
  have high := st.high
  have low := st.low
  refine ⟨u,path,rfl,mem,time,⟨⟨rfl,Install.run_well st.well member,
    (same _ (by decide)).trans st.bank, (same _ (by decide)).trans st.ptr,
    high,low,st.fits,(same _ (by omega)).trans st.header,?_,?_⟩,
    (same _ (by decide)).trans st.dest,st.above,st.room⟩⟩
  · intro i
    exact (same _ (by omega)).trans (st.tags i)
  · intro a ha
    exact (same _ (by omega)).trans (st.clean a ha)


structure Returned (F p out n T : ℕ) (s : LinftySVP.Algorithm.State) (x : List Bool)
    (y : Exit Mark) : Prop where
  live : y.state.halted = false
  next : y.state.pc = s.pc + (48+16*n)
  well : LinftySVP.Algorithm.WellFormed y.state
  result : Export.Result out (ShortBits.cap x.length) y.value.journal.length
    y.value.guest.mem y.state.mem
  regs : Regs F 0 y.state.mem
  clean : Clean F y.state.mem
  frame : ∀ i < F, i ≠ 217 → (i < 220 ∨ 240 ≤ i) →
    (i < out ∨ out + ShortBits.cap x.length < i) → y.state.mem i = s.mem i
  input : ∀ i ≤ x.length, y.state.mem (p+i) = s.mem (p+i)
  elapsed : y.state.time ≤ s.time + price F p s.pc n x.length T
  peak : y.state.peak ≤ s.peak + 2 * price F p s.pc n x.length T

structure Run (H G : LinftySVP.Algorithm.Program) (F p out : ℕ)
    (s : LinftySVP.Algorithm.State) (x : List Bool) (T : ℕ) (μ : PMF (Exit Mark)) : Prop where
  physical : Segment H s (ticks x.length T) μ
  exactLaw : μ.map result = LinftySVP.Algorithm.execute G x (T+1)
  valid : ∀ y ∈ μ.support, Returned F p out G.length T s x y
  copied : ∀ y ∈ μ.support, ∀ bits, Spec.Stores y.value.guest.mem bits →
    bits.length ≤ ShortBits.cap x.length →
    y.state.mem 224 = 1 ∧ Spec.Stores (Export.view out y.state.mem) bits

theorem call (pl : Placed H s.pc (code s.pc G)) (st : Start F p out s x)
    {total correct : LinftySVP.Algorithm.Memory → Prop} (sol : Spec.Trial G x T total correct) :
    ∃ μ, Run H G F p out s x T μ := by
  unfold code at pl
  obtain ⟨u,path,pc,mem,tm,su⟩ := setup_run (Compile.placed_left pl) st
  have mid : Placed H u.pc (Install.code u.pc ++ Export.linkedCode (u.pc+15) G) := by
    rw [pc, show s.pc+2+15 = s.pc+17 by omega]
    exact Compile.placed_right pl
  obtain ⟨t,install⟩ := Install.install (Compile.placed_left mid) su.live su.well su.bank su.ptr
    su.high su.low su.fits su.header su.tags su.clean
  have cap : t.mem 217 = (ShortBits.cap x.length:ℤ) := by
    rw [install.frame 217 (by have := su.high; omega) (by decide),mem,
      Finsupp.update_apply,ite_eq_left rfl]
  have ptr : t.mem 216 = (out:ℤ) :=
    (install.frame 216 (by have := su.high; omega) (by decide)).trans su.dest
  have low := su.low
  have sep := su.above
  obtain ⟨ν,cert,_⟩ := Export.linked_trial (base:=u.pc+15) (Compile.placed_right mid) install.entry sol
    ptr cap (by omega) su.room
  let steps := 2 + Install.ticks (x.length+1)
  have first : LinftySVP.Algorithm.run H steps s = PMF.pure t := by
    unfold steps
    rw [LinftySVP.Algorithm.run_add,path,PMF.pure_bind,install.run_eq]
  have span := cert.physical.prepend first
  refine ⟨ν.map (Exit.after steps), span, ?_, ?_, ?_⟩
  · rw [PMF.map_comp]
    exact cert.exactLaw
  · intro y hy
    have phys := span.physical _ hy
    have wf := Install.run_well st.well phys
    have peak := LinftySVP.Algorithm.peak_le_initial_plus_twice_elapsed _ _ _ _ st.well phys
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    have post := cert.returned z hz
    have frame (i : ℕ) (hi : i < F) (hs : i ≠ 217) (ho : i < 220 ∨ 240 ≤ i)
        (ht : i < out ∨ out + ShortBits.cap x.length < i) :
        z.state.mem i = s.mem i := by
      rw [post.frame _ hi ho ht, install.frame _ hi ho, mem, Finsupp.update_apply, ite_eq_right hs]
    have elapsed : z.state.time ≤ s.time + price F p s.pc G.length x.length T := by
      have a := post.time
      rw [pc, show s.pc+2+15 = s.pc+17 by omega] at a
      have i := install.time
      rw [tm,pc] at i
      unfold price
      omega
    refine ⟨post.live, ?_, wf, post.result, post.regs, post.clean, frame, ?_, elapsed, ?_⟩
    · change z.state.pc = _
      rw [post.stop, Export.linked_length, pc]
      omega
    · intro i hi
      have := su.fits
      exact frame _ (by omega) (by omega) (by omega) (by omega)
    · simp only [Exit.after] at peak ⊢
      omega
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact (cert.returned z hz).copied

theorem svp {ρ : ℝ} (hs : Spec.ExactSVP G ρ) :
    ∃ T, CVP.Parameters.HasRate T ρ ∧
      ∀ (m n : ℕ) (A : Spec.Basis m n), 0 < n → LinearIndependent ℚ A.col →
      ∀ (H : LinftySVP.Algorithm.Program) (s : LinftySVP.Algorithm.State) (F p out : ℕ),
        Placed H s.pc (code s.pc G) → Start F p out s (Spec.svpBits A) →
        ∃ μ, Run H G F p out s (Spec.svpBits A) (T n (Spec.svpBits A).length) μ ∧
          (2:ℝ≥0∞)/3 ≤ μ.toOuterMeasure {y | y.state.mem 224 = 1 ∧
            ∃ z, Spec.Stores (Export.view out y.state.mem) (Spec.answer z) ∧ Spec.Shortest A z} := by
  obtain ⟨τ, rate, solve⟩ := hs
  refine ⟨τ,rate,?_⟩
  intro m n A hn ha H s F p out pl st
  have trial := solve m n A hn ha
  obtain ⟨μ,r⟩ := call pl st trial
  refine ⟨μ,r,?_⟩
  have success := trial.2
  rw [← r.exactLaw, PMF.toOuterMeasure_map_apply] at success
  apply success.trans
  apply μ.toOuterMeasure_mono
  rintro y ⟨⟨z,stored,best⟩,hy⟩
  obtain ⟨status,here⟩ := r.copied y hy _ stored (ShortBits.shortest_answer_length A ha best)
  exact ⟨status,z,here,best⟩

end CVPRelease.VectorCall
