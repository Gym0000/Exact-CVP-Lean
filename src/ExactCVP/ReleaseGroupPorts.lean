import ExactCVP.ReleaseGroupClear

/-! # Physical handoff with no cost for inactive caller words -/
namespace CVPRelease.GroupClear
open LinftySVP.Algorithm (Program State Memory)
open FlagImage (Local)
open RectSetup (Bank Raw)
open Spec (Coeff)
open GroupGate (Data)
open GroupEngine (Budget)

variable {m n a b c q : ℕ} {p : Bank} {C : Twice.Cleared m n}
    {X : RecoverRows.Arrays n a b q} {R : Twice.Tables n a b c} {h : Coeff n}
    {P : Program} {s z : State} {u v : Memory}

theorem Done.raw (d : Done u v) (r : Raw p C X R h u) : Raw p C X R h v := by
  have high (i : ℕ) (hi : 265 ≤ i) := d.live i (by omega)
  refine ⟨r.space,?_,r.represents,r.data.keep r.space (fun i hi _ => high i hi),
    fun i hi => (high _ (r.space.high.trans hi)).trans (r.clean _ hi)⟩
  have a := r.ports
  cases a
  constructor <;> rw [d.live _ (by decide)] <;> assumption

def linkCode (pc : ℕ) := RectPorts.code pc ++ code (pc+15)

theorem link_length (pc : ℕ) : (linkCode pc).length = 56 := by
  rw [linkCode,List.length_append,RectPorts.length,length]

def limit (D : Data m n) (b : Budget) (pc : ℕ) :=
  let L := (max (D.p+b.growth) (max (max n D.Q) (max m (pc+15)))).size
  (1 + 3*L + Nat.pow (L+3) 2) * RectPorts.ticks + fee

theorem upper (D : Data m n) (B : Budget) (pc : ℕ)
    (ha : a ≤ D.Q) (hb : b ≤ D.Q) (hc : c ≤ D.Q)
    (hf : p.free ≤ D.p+B.growth) :
    RectPorts.fee p n a b c m pc + fee ≤ limit D B pc := by
  have hi : max (RectPorts.top p n a b c m) (pc+15) ≤
      max (D.p+B.growth) (max (max n D.Q) (max m (pc+15))) := by
    unfold RectPorts.top;omega
  have w := Nat.size_le_size hi
  simp only [RectPorts.fee,RectPorts.addrWidth_eq,limit,Nat.pow_eq]
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 w) _)
    (Nat.pow_le_pow_left (Nat.add_le_add_right w 3) 2)

structure Safe (u v : Memory) : Prop where
  zero : ∀ i ∈ vacant, v i = 0
  keep : ∀ i, (134 ≤ i ∧ i ≤ 135) ∨ (165 ≤ i ∧ i ≤ 188) ∨ 257 ≤ i → v i = u i

theorem Safe.width (h : Safe u v) {w : ℕ}
    (bound : ∀ i, (134 ≤ i ∧ i ≤ 135) ∨ (165 ≤ i ∧ i ≤ 188) →
      LinftySVP.Algorithm.bits (u i) ≤ w) :
    ∀ i, 134 ≤ i → i < 200 → LinftySVP.Algorithm.bits (v i) ≤ w := by
  intro i lo hi
  by_cases hit : i ∈ vacant
  · rw [h.zero i hit]; exact Nat.zero_le _
  rw [vacant_at] at hit
  rw [h.keep _ (by omega)]
  exact bound i (by omega)

theorem link_run (input : RectPorts.Live p C X R h s.mem)
    (live : s.halted = false) (site : Guest.Placed P s.pc (linkCode s.pc)) :
    ∃ z, Local P s z (RectPorts.fee p n a b c m s.pc + fee) ∧ z.pc = s.pc+56 ∧
      Safe s.mem z.mem ∧ Raw p C X R h z.mem := by
  unfold linkCode at site
  obtain ⟨y,ret⟩ := RectPorts.placed input live (Compile.placed_left site)
  have next := Compile.placed_right site
  rw [RectPorts.length,← ret.physical.pc] at next
  obtain ⟨z,mv,pc,out⟩ := execute ret.physical.live next
  have mem : y ∈ (LinftySVP.Algorithm.run P RectPorts.ticks s).support := by rw [ret.run_eq];simp
  have start : Local P s y (RectPorts.fee p n a b c m s.pc) :=
    ⟨⟨_,Nat.le_of_add_le_add_left ((PublicCopy.live_ticks mem ret.physical.live).trans ret.time),
      ret.run_eq⟩,ret.time,ret.physical.live⟩
  refine ⟨z,start.join mv,by rw [pc,ret.physical.pc],⟨out.zero,?_⟩,out.raw ret.raw⟩
  intro i hi
  exact (out.live _ (by omega)).trans (ret.path.frame _ (by rw [RectPorts.mem_writes];omega))

#print axioms linkCode
#print axioms link_run
#print axioms upper
end CVPRelease.GroupClear
