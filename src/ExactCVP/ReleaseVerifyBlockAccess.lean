import ExactCVP.ReleaseVerifyBlockRuns

/-! # Address safety of each executed instruction, with the singleton boundary -/
namespace CVPRelease.VerifyBlock

open CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Chunks (Access indirect)

variable {N base j v : ℕ} {W : Window} {hN : 0 < N} {x : Block N}
  {r : Option ℕ} {H : Program} {s t z : State}

/-- With zero-based elapsed ticks, only 18, 19, 20 can read indirectly.
These functions give the data and absolute addresses, including CA order. -/
def event (hN : 0 < N) (base : ℕ) (x : Block N) (r : Option ℕ) (j : ℕ) : Option Access :=
  match r with
  | none => none
  | some a =>
    let p := decode hN a
    if j = 18 then some (.read (abAddr base p) (x.ab p.1 p.2.1))
    else if j = 19 then some (.read (bcAddr base p) (x.bc p.2.1 p.2.2))
    else if j = 20 then some (.read (caAddr base p) (x.ca p.2.2 p.1))
    else none

theorem schedule_at (hj : j < (schedule hN base x r).length) :
    (schedule hN base x r)[j] = event hN base x r j := by
  cases r with
  | none => exact List.getElem_replicate hj
  | some a =>
    have bound : j < 29 := hj
    interval_cases j <;> rfl

theorem Return.at_tick (ret : Return W hN base x r H s t)
    (hj : j < ticks r) (hz : z ∈ (run H j s).support) :
    indirect z.mem H[z.pc]? = event hN base x r j := by
  have len : j < (schedule hN base x r).length := by rw [schedule_length]; exact hj
  exact (ret.access j len z hz).trans (schedule_at len)

/-- This statement excludes every store and bounds every effective load by
the actual three table intervals, independently of the accounting window. -/
theorem Return.indirect_safe (ret : Return W hN base x r H s t)
    (encoded : BlockABI.Encoded s.mem base x)
    (hj : j < ticks r) (hz : z ∈ (run H j s).support) :
    indirect z.mem H[z.pc]? = none ∨
    ∃ a, indirect z.mem H[z.pc]? = some (.read a (s.mem a)) ∧ r.isSome = true ∧
      ((j = 18 ∧ a ∈ rg base (N*N)) ∨
       (j = 19 ∧ a ∈ rg (base+N*N) (N*N)) ∨
       (j = 20 ∧ a ∈ rg (base+N*N+N*N) (N*N))) := by
  rw [ret.at_tick hj hz]
  cases r with
  | none => exact .inl rfl
  | some a =>
    obtain ⟨ab,bc,ca⟩ := in_tables base (decode hN a)
    obtain ⟨ra,rb,rc⟩ := read_encoded encoded (decode hN a)
    simp only [event]
    split_ifs with i k l
    · exact .inr ⟨_, by rw [ra], rfl, .inl ⟨i, ab⟩⟩
    · exact .inr ⟨_, by rw [rb], rfl, .inr (.inl ⟨k, bc⟩)⟩
    · exact .inr ⟨_, by rw [rc], rfl, .inr (.inr ⟨l, ca⟩)⟩
    · exact .inl rfl

/-- N = 1 has three single-word regions. Even a huge or rejected candidate
reads just these three words, and the last read is exactly the last slot. -/
theorem singleton_access {one : Block 1}
    (ret : Return W (by decide) base one (some v) H s t)
    (hj : j < 29) (hz : z ∈ (run H j s).support) :
    indirect z.mem H[z.pc]? =
      if j = 18 then some (.read base (one.ab 0 0))
      else if j = 19 then some (.read (base+1) (one.bc 0 0))
      else if j = 20 then some (.read (base+2) (one.ca 0 0))
      else none := by
  have eq : decode (N := 1) (by decide) v = (0,0,0) := Subsingleton.elim _ _
  rw [ret.at_tick hj hz]
  simp [event, eq, abAddr, bcAddr, caAddr]

/-- Candidate-side contract for low as well as high bases. This only
requires separation for the three loaded words, even if the rest of the
table overlaps the scratch area. -/
theorem supplied_runs {m : Memory} (hN : 0 < N) (free : Separate base (decode hN v))
    (dim : m 210 = (N : ℤ)) (ptr : m 212 = (base : ℤ)) (encoded : BlockABI.Encoded m base x)
    (flag : m 246 = 1) (word : m 245 = (v : ℤ)) :
    Runs (window base N (width x (some v))) text m 29 writes
      (fun u => BlockABI.Result u (verify hN x (some v)) ∧
        BlockABI.observe N u = verify hN x (some v)) := by
  have bound : v.size ≤ width x (some v) := by
    change v.size ≤ max (height x) (bitCount v)
    rw [bitCount_eq]
    exact le_max_right ..
  apply runs (base := base) (r := some v)
  refine ⟨(room_window ..).ctrl, ⟨flag, word⟩, ?_⟩
  rintro a eq
  obtain rfl := Option.some.inj eq
  exact ⟨room_window .., free, Widths.of_fits _ bound (fits_of_height _ (le_max_left ..)),
    dim, ptr, encoded⟩

#print axioms event
#print axioms schedule_at
#print axioms Return.indirect_safe
#print axioms singleton_access
#print axioms supplied_runs

end CVPRelease.VerifyBlock
