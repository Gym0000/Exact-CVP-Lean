import ExactCVP.ReleaseVarianceRAMRuns

/-!
# Relocation and indirect data

A local check ensures that the successor of each indirect instruction
arithmetically consumes the value just loaded or stored. This supplies
a width bound even for the indirect data words omitted by InstructionBounds.
The local image fixes the data width while the host pays its own jump prices.
-/

namespace CVPRelease.VarianceRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits tapeBound)
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Algorithm (init step_deterministic deterministicState run_add run_halted)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open GaussRAM (relocate Aligned PriceTrace)
open CenterRAM (image image_at relocated uses)


def transferReg : Instr → Option ℕ
  | .load r _ | .store _ r => some r
  | .const .. | .add .. | .sub .. | .mul .. | .ediv .. | .emod ..
  | .jmpPos .. | .randBit .. | .halt => none

def valid : Instr → Bool
  | .halt | .randBit .. => false
  | .const .. | .add .. | .sub .. | .mul .. | .ediv .. | .emod ..
  | .jmpPos .. | .load .. | .store .. => true

def nextUses (op : Instr) (tail : Program) : Bool :=
  match transferReg op with
  | none => true
  | some r => match tail with
    | [] => false
    | i :: _ => uses r i

def checked : Program → Bool
  | [] => true
  | i :: tail => valid i && nextUses i tail && checked tail

private theorem append_checked {a b : Program} (ha : checked a = true)
    (hb : checked b = true) : checked (a ++ b) = true := by
  induction a with
  | nil => exact hb
  | cons i tail ih =>
    rw [checked, Bool.and_eq_true, Bool.and_eq_true] at ha
    rw [List.cons_append, checked, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨ha.1.1, ?_⟩, ih ha.2⟩
    have h := ha.1.2
    unfold nextUses at h ⊢
    cases eq : transferReg i with
    | none => rfl
    | some r =>
      rw [eq] at h
      cases tail with
      | nil => cases h
      | cons => exact h

private def Pass (t : Text) : Prop :=
  ∀ pc, checked (fragment ctl (lowered t) pc) = true

private theorem pass_seq {a b : Text} (ha : Pass a) (hb : Pass b) : Pass (.seq a b) := by
  intro pc
  change checked (fragment ctl (.seq (lowered a) (lowered b)) pc) = true
  rw [LinftySVP.Algorithm.Structured.fragment_seq]
  exact append_checked (ha _) (hb _)

private theorem pass_loop {r : Fin 256} {t : Text} (h : Pass t) : Pass (.whilePos r t) := by
  intro pc
  change checked (fragment ctl (.whilePos r.val (lowered t)) pc) = true
  rw [LinftySVP.Algorithm.Structured.fragment_whilePos, List.append_assoc]
  exact append_checked rfl (append_checked (h _) rfl)

theorem image_checked : checked (image text) = true := by
  have ok : Pass body := by
    unfold body
    apply pass_seq (fun _ => rfl)
    apply pass_seq (fun _ => rfl)
    exact pass_seq (fun _ => rfl) (fun _ => rfl)
  have all : Pass text := by
    unfold text scan loop
    exact pass_seq (pass_seq (fun _ => rfl) (pass_loop ok)) (fun _ => rfl)
  exact all 0

variable {P Q : Program} {s v z : State} {i : Instr} {base pc fuel cells d L : ℕ}
  {W : Window} {u : Memory}

theorem checked_fetch (h : checked Q = true) (fetch : Q[pc]? = some i) :
    valid i = true ∧ (∀ r, transferReg i = some r →
      ∃ op, Q[pc+1]? = some op ∧ uses r op = true) := by
  induction Q generalizing pc with
  | nil => simp at fetch
  | cons a tail ih =>
    rw [checked, Bool.and_eq_true, Bool.and_eq_true] at h
    cases pc with
    | zero =>
      obtain rfl : a = i := Option.some.inj fetch
      refine ⟨h.1.1, ?_⟩
      intro r reg
      have f := h.1.2
      rw [nextUses, reg] at f
      cases tail with
      | nil => cases f
      | cons b rest => exact ⟨b, rfl, f⟩
    | succ pc => exact ih h.2 (pc := pc) fetch

theorem valid_step (ok : valid i = true) (live : s.halted = false)
    (fetch : P[s.pc]? = some i) : step P s = PMF.pure (deterministicState s i) := by
  apply step_deterministic P s i live fetch
  · rintro rfl; cases ok
  · rintro _ rfl; cases ok

/-- Evidence on the actual prefixes of the enclosing program. -/
def LocalPrefix (P : Program) (base L : ℕ) (s : State) (fuel cells d : ℕ) : Prop :=
  ∀ j < fuel, ∀ v ∈ (run P j s).support, v.halted = false ∧
    base ≤ v.pc ∧ v.pc < L ∧ ∃ i, P[v.pc]? = some i ∧ valid i = true ∧
    InstructionBounds cells d v.mem i ∧ ∀ r, transferReg i = some r →
      v.pc+1 < L ∧ ∃ op, P[v.pc+1]? = some op ∧ uses r op = true

private theorem more (P : Program) (j : ℕ) (s : State) :
    run P (j+1) s = (step P s).bind (run P j) := rfl

private theorem live_fetch (live : s.halted = false) (path : run Q (fuel+1) s = PMF.pure z)
    (done : z.halted = false) : ∃ i, Q[s.pc]? = some i := by
  cases fetch : Q[s.pc]? with
  | some i => exact ⟨i, rfl⟩
  | none =>
    have stop : step Q s = PMF.pure {s with halted := true} := by
      simp [step, FasterSVP.RAM.step, live, fetch]
    rw [more, stop, PMF.pure_bind, run_halted _ _ _ rfl] at path
    rw [← ExpLoop.same_state path] at done
    contradiction

private theorem transfer (ok : checked Q = true) (code : At P base (Q.map (relocate base)))
    (a : Aligned base s v) (path : run Q fuel s = PMF.pure z) (done : z.halted = false)
    (bounds : LinftySVP.Algorithm.LinkedBounds.PrefixBounds Q s fuel cells d) :
    LocalPrefix P base (base+Q.length) v fuel cells d := by
  induction fuel generalizing s v with
  | zero => intro j hj; omega
  | succ n ih =>
    obtain ⟨op, fetch⟩ := live_fetch a.left path done
    obtain ⟨allowed, after⟩ := checked_fetch ok fetch
    obtain ⟨atPc, inside⟩ := relocated code fetch
    have hit : P[v.pc]? = some (relocate base op) := a.pc.symm ▸ atPc
    have good : valid (relocate base op) = true := by cases op <;> exact allowed
    rintro (_ | j) hj y hy
    · obtain rfl : y = v := (PMF.mem_support_pure_iff _ _).mp hy
      have pos := a.pc
      refine ⟨a.right, by omega, by omega, _, hit, good, ?_, ?_⟩
      · rw [a.mem]
        exact GaussRAM.bounds_relocate base (bounds 0 (Nat.succ_pos _) s
          ((PMF.mem_support_pure_iff _ _).mpr rfl) a.left op fetch)
      · intro r hr
        have eq : transferReg (relocate base op) = transferReg op := by cases op <;> rfl
        rw [eq] at hr
        obtain ⟨b, get, use⟩ := after r hr
        obtain ⟨read, lim⟩ := relocated code get
        rw [← Nat.add_assoc, ← a.pc] at read
        exact ⟨by omega, _, read, CenterRAM.uses_shift base use⟩
    · rw [more, valid_step allowed a.left fetch, PMF.pure_bind] at path
      rw [more, valid_step good a.right hit, PMF.pure_bind] at hy
      apply ih (a.advance op) path _ j (Nat.lt_of_succ_lt_succ hj) y hy
      intro l hl x hx
      apply bounds (l+1) (Nat.succ_lt_succ hl) x
      rwa [more, valid_step allowed a.left fetch, PMF.pure_bind]

theorem local_prefix (path : Steps W text s.mem u fuel) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered text) s.pc)) :
    LocalPrefix P s.pc (s.pc+110) s fuel W.hi (W.env 110).width := by
  obtain ⟨y, _, _, running, exec⟩ := path (init s.mem) rfl
  have ref := exec (image text) rfl (At.self _) 110 (by rw [text_size]; exact le_rfl)
  rw [image_at] at code
  have h := transfer image_checked code (s := init s.mem) (v := s)
    ⟨rfl, rfl, rfl, live⟩ ref.run (running rfl) ref.prefix
  rwa [show (image text).length = 110 by
    rw [image, LinftySVP.Algorithm.Structured.fragment_length, text_size]] at h

theorem LocalPrefix.bounds (h : LocalPrefix P base L s fuel cells d) :
    LinftySVP.Algorithm.LinkedBounds.PrefixBounds P s fuel cells d := by
  intro j hj v hv _ op fetch
  obtain ⟨_, _, _, i, read, _, b, _⟩ := h j hj v hv
  exact (Option.some.inj (read.symm.trans fetch)) ▸ b

theorem LocalPrefix.trace (h : LocalPrefix P base L s fuel cells d)
    (path : run P fuel s = PMF.pure z) : ∃ q ops, PriceTrace P s z fuel q ops := by
  induction fuel generalizing s with
  | zero =>
    have eq : s = z := ExpLoop.same_state path
    exact ⟨fun _ => s, fun _ => .halt, rfl, eq,
      fun j hj => by obtain rfl := Nat.eq_zero_of_le_zero hj; rfl,
      fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨live, _, _, op, fetch, ok, _⟩ :=
      h 0 (by omega) s ((PMF.mem_support_pure_iff _ _).mpr rfl)
    let u := deterministicState s op
    have split (j : ℕ) : run P (j+1) s = run P j u := by
      rw [more, valid_step ok live fetch, PMF.pure_bind]
    have tail : LocalPrefix P base L u n cells d := by
      intro j hj y hy
      exact h (j+1) (by omega) y (by rwa [split])
    rw [split] at path
    obtain ⟨v, ops, tr⟩ := ih tail path
    refine ⟨fun j => Nat.casesOn j s v, fun j => Nat.casesOn j op ops, rfl, tr.finish,
      ?_, ?_, ?_⟩
    · rintro (_ | j) hj
      · rfl
      · rw [split]
        exact tr.path j (by omega)
    · rintro (_ | j) hj
      · exact fetch
      · exact tr.fetch j (by omega)
    · rintro (_ | j) hj
      · exact tr.start
      · exact tr.next j (by omega)

#print axioms image_checked
#print axioms local_prefix
#print axioms LocalPrefix.trace

end CVPRelease.VarianceRAM
