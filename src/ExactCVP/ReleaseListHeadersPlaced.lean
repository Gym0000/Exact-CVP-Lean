import ExactCVP.ReleaseListHeadersRun

/-! # Relocation, the actual sparse RAM bill, and the frame at every prefix -/
namespace CVPRelease.ListHeaders

open LinftySVP.Algorithm (Memory State Program bits addressBits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagImage (Local)

variable {v : Variant} {a : Args} {d : View} {m n F : ℕ} {s u : Memory}
  {P : Program} {x y : State}

/-- This stronger version of cleanliness also specifies minimality. -/
def FirstClean (F : ℕ) (s : Memory) : Prop := ∀ i, Guest.Clean i s ↔ F ≤ i

structure Frame (F : ℕ) (s u : Memory) : Prop where
  unchanged : ∀ i, 189 ≤ i → u i = s i
  before : ∀ i, 257 ≤ i → i < F → u i = s i
  tail : ∀ i ≥ F, u i = s i
  clean : Guest.Clean F s → Guest.Clean F u
  least : FirstClean F s → FirstClean F u

theorem frame (lo : 265 ≤ F) (fr : SameOutside (writes v) s u) : Frame F s u := by
  have high (i : ℕ) (hi : 189 ≤ i) : u i = s i :=
    fr i (fun bad => (by have := writes_low v bad; omega))
  have tail (i : ℕ) (hi : F ≤ i) := high i (by omega)
  refine ⟨high, fun i l _ => high i (by omega), tail,
    fun h i hi => (tail i hi).trans (h i hi), ?_⟩
  intro first j
  constructor
  · intro hj
    have le := (first (max j 189)).mp (fun i hi => (high i (by omega)).symm.trans (hj i (by omega)))
    omega
  · exact fun hj i hi => (tail i (hj.trans hi)).trans ((first j).mpr hj i hi)

theorem Frame.high (h : Frame F s u) : GridArgs.High s u := fun i hi => h.unchanged i (by omega)

theorem ticks_bound (v : Variant) : ticks v ≤ 24 := by cases v <;> decide

theorem address_bound (v : Variant) (F pc : ℕ) :
    addressBits (max F (pc + ticks v)) ≤ F.size + pc.size + 6 := by
  have b := (Nat.size_le_size (ticks_bound v)).trans (by decide : Nat.size 24 ≤ 5)
  have bound : (pc + ticks v).size ≤ F.size + pc.size + 5 + 1 :=
    ScalarBounds.size_add (by omega) (by omega)
  rcases le_total F (pc + ticks v) with h | h
  · rw [max_eq_right h]; exact bound
  · rw [max_eq_left h]; change F.size ≤ _; omega

/-- A common quadratic bound in binary lengths, uniform over the three images. -/
def budget (m n : ℕ) (a : Args) (d : View) (pc : ℕ) :=
  TapeRAM.unitPrice (width m n a d) (a.F.size + pc.size + 6) * 24

theorem price_le (v : Variant) (m n : ℕ) (a : Args) (d : View) (pc : ℕ) :
    price v m n a d pc ≤ budget m n a d pc :=
  Nat.mul_le_mul (TapeRAM.unitPrice_mono (L := width m n a d) (address_bound v a.F pc))
    (ticks_bound v)

theorem ticks_le (v : Variant) (m n : ℕ) (a : Args) (d : View) (pc : ℕ) :
    ticks v ≤ price v m n a d pc := by
  unfold price
  exact Nat.le_mul_of_pos_left _ (by omega)

def Result (v : Variant) (m n : ℕ) (a : Args) (d : View) (s u : Memory) : Prop :=
  Header m n a d u ∧ Loaded v m n a s u ∧ Frame a.F s u

structure Placed (v : Variant) (m n : ℕ) (a : Args) (d : View) (P : Program)
    (x y : State) : Prop extends CacheRAM.Charged (window m n a d) P x y (text v)
    (ticks v) (ticks v) (writes v) (Result v m n a d x.mem) where
  bill : DenomRAM.Billed P x y (ticks v)
  high : 265 ≤ a.F

theorem placed (h : Input v m n a d x.mem) (live : x.halted = false)
    (site : Guest.Placed P x.pc (code v x.pc)) : ∃ y, Placed v m n a d P x y := by
  obtain ⟨u, path, header, src⟩ := exact_run h
  have out : Result v m n a d x.mem u := ⟨header, src, frame h.high path.frame⟩
  obtain ⟨y, charged⟩ := CacheRAM.charge path out (text_size v) live (P := P) site
  exact ⟨y, charged, QueryRAM.billed path (deterministic v) live site charged.deterministic
    charged.live, h.high⟩

namespace Placed
variable (r : Placed v m n a d P x y)
include r

theorem header : Header m n a d y.mem := r.result.1
theorem loaded : Loaded v m n a x.mem y.mem := r.result.2.1
theorem kept : Frame a.F x.mem y.mem := r.result.2.2

theorem local_run : Local P x y (price v m n a d x.pc) :=
  ⟨⟨ticks v, ticks_le .., r.deterministic⟩, r.cost, r.live⟩

theorem resume (fuel : ℕ) : run P (ticks v + fuel) x = run P fuel y := by
  rw [run_add, r.deterministic, PMF.pure_bind]

theorem library :
    Runs (window m n a d) (text v) x.mem (ticks v) (writes v)
      (fun u => u = y.mem ∧ Result v m n a d x.mem u) :=
  r.exactPath.runs ⟨rfl, r.result⟩

theorem frames {j : ℕ} {z : State} (hj : j ≤ ticks v) (hz : z ∈ (run P j x).support) :
    Frame a.F x.mem z.mem := frame r.high (r.frame_at hj hz)

theorem prefix_safe :
    TapeRAM.PrefixSafe P x (ticks v) (price v m n a d x.pc) (writes v) := by
  intro j hj z hz
  have time := (QueryRAM.prefix_word r.deterministic r.local_run.time hj hz 0).1
  have growth := TapeRAM.run_growth hz
  have cap : TapeRAM.baseline z ≤ TapeRAM.baseline x + 2*price v m n a d x.pc := by omega
  exact ⟨r.live_at hj hz, r.frame_at hj hz, time,
    (le_max_left ..).trans cap, (le_max_right ..).trans cap⟩

end Placed

/-- A uniform return memory works for every live placement, including a
prefix of a longer program with arbitrary trailing instructions. -/
theorem uniform (h : Input v m n a d s) :
    Runs (window m n a d) (text v) s (ticks v) (writes v) (fun u =>
      Result v m n a d s u ∧ ∀ (Q : Program) (z : State), z.mem = s → z.halted = false →
        Guest.Placed Q z.pc (code v z.pc) → ∃ y, y.mem = u ∧ Placed v m n a d Q z y) ∧
    PrefixIn (text v) s (ticks v) (writes v) := by
  obtain ⟨u, path, header, src⟩ := exact_run h
  refine ⟨path.runs ⟨⟨header, src, frame h.high path.frame⟩, ?_⟩, path.writes⟩
  rintro Q z rfl live site
  obtain ⟨y, r⟩ := placed h live site
  obtain ⟨w, mem, _, _, spans⟩ := path.steps z rfl
  have hy : y ∈ (run Q (ticks v) z).support := by rw [r.deterministic]; simp
  rw [(spans Q live site _ le_rfl).run, PMF.mem_support_pure_iff] at hy
  exact ⟨y, hy.symm ▸ mem, r⟩

#print axioms frame
#print axioms price_le
#print axioms placed
#print axioms Placed.local_run
#print axioms Placed.library
#print axioms Placed.prefix_safe
#print axioms uniform
end CVPRelease.ListHeaders
