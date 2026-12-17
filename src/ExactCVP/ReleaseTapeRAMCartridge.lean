import ExactCVP.ReleaseTapeRAMNumber

/-! # A fixed raw-input adapter and closed RAM images -/

namespace CVPRelease.TapeRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

/-- The input is any bit list of the desired length. The header is its only
live input cell. The scratch and output can already contain payload words. -/
def tapeProgram : LinftySVP.Algorithm.Program :=
  compileWith ctl (lowered (cartridge tapeText))

def numberProgram : LinftySVP.Algorithm.Program :=
  compileWith ctl (lowered (cartridge numberText))

theorem tapeProgram_length : tapeProgram.length = 19 := rfl
theorem numberProgram_length : numberProgram.length = 34 := rfl

noncomputable def bodyEntry (s : LinftySVP.Algorithm.State) := Pilot.B.drawExec headerOps s

variable {P : LinftySVP.Algorithm.Program} {s : LinftySVP.Algorithm.State}
  {m : LinftySVP.Algorithm.Memory} {w : Window} {L k d : ℕ}
  {α : Type} {μ : PMF α} {out : α → LinftySVP.Algorithm.State} {R W : Finset ℕ}

/-- Physical entry after loading register 200 with the base and 201 with
the actual length in cell 0. The initial absolute PC need not be zero. -/
structure Boot (w : Window) (P : LinftySVP.Algorithm.Program) (s : LinftySVP.Algorithm.State)
    (L : ℕ) (body : Text) : Prop where
  span : Span w P.length P s (bodyEntry s) 3
  pc : (bodyEntry s).pc = s.pc + 3
  live : (bodyEntry s).halted = false
  args : Args (bodyEntry s).mem 258 L
  access : Accesses P s 3 {0, 201} arguments
  placed : At P (bodyEntry s).pc (image body (bodyEntry s).pc)

theorem boot {body : Text} (top : 258 + L ≤ w.hi) (len : s.mem 0 = (L : ℤ))
    (live : s.halted = false) (placed : At P s.pc (image (cartridge body) s.pc)) :
    Boot w P s L body := by
  have atOps : At P s.pc (image (block headerOps) s.pc) := placed.first
  obtain ⟨span, _, pc, ok, ready⟩ := Pilot.B.DrawBlock.placed (s := s)
    (header_ok top len) live atOps (Pilot.B.drawPlacement_end atOps (by decide))
  refine ⟨span, pc, ok, ready, header_access top len live atOps, ?_⟩
  rw [show (bodyEntry s).pc = s.pc + 3 from pc]
  exact placed.second

theorem Boot.reads {body : Text} (h : Boot w P s L body)
    (rd : AtSteps P k (bodyEntry s) (Reads R)) :
    AtSteps P (3+k) s (Reads ({0, 201} ∪ R)) := by
  refine atSteps_join h.span.run (h.access.mono Finset.subset_union_left
    (Finset.Subset.refl _)).1 ?_
  exact fun n hn z hz live i fetch a ha =>
    Finset.mem_union_right _ (rd n hn z hz live i fetch a ha)

theorem Boot.call {body : Text} (h : Boot w P s L body)
    (c : Call w P (bodyEntry s) k d W μ out) :
    Call w P s (3+k) (3+d) (arguments ∪ W) μ out :=
  c.prepend h.span h.pc h.access.2

theorem raw_tape (top : 258 + L ≤ w.hi) (len : s.mem 0 = (L : ℤ))
    (live : s.halted = false) (placed : At P s.pc (image (cartridge tapeText) s.pc)) :
    Boot w P s L tapeText ∧ TapeRun w P (bodyEntry s) 258 L ∧
    Call w P s (3+tapeTicks L) 18 (arguments ∪ tapeWrites 258 L)
      (tapeLaw L) (tapeOut (bodyEntry s)) ∧
    AtSteps P (3+tapeTicks L) s (Reads ({0,201} ∪ tapeReads)) := by
  have start := boot top len live placed
  have h := tape_run (by decide : 257 < 258) top start.args start.live start.placed
  exact ⟨start, h, start.call h.call, start.reads h.reads⟩

theorem raw_number (top : 258 + L ≤ w.hi) (wide : L ≤ w.width) (len : s.mem 0 = (L : ℤ))
    (live : s.halted = false) (placed : At P s.pc (image (cartridge numberText) s.pc)) :
    Boot w P s L numberText ∧
    ∃ ret, NumberRun w P (bodyEntry s) 258 L ret ∧
      Call w P s (3+numberTicks L) 33 (arguments ∪ numberWrites 258 L) (numberLaw L) ret ∧
      AtSteps P (3+numberTicks L) s (Reads ({0,201} ∪ numberReads 258 L)) := by
  have start := boot top len live placed
  obtain ⟨ret, h⟩ := number_run (by decide : 257 < 258) top wide start.args start.live start.placed
  exact ⟨start, ret, h, start.call h.call, start.reads h.reads⟩

theorem raw_tape_prefixIn (top : 258 + L ≤ w.hi) (len : m 0 = (L : ℤ)) :
    PrefixIn (cartridge tapeText) m (3+tapeTicks L) (arguments ∪ tapeWrites 258 L) := by
  rintro P s rfl live placed
  exact (raw_tape top len live placed).2.2.1.writes

theorem raw_number_prefixIn (top : 258 + L ≤ w.hi) (wide : L ≤ w.width)
    (len : m 0 = (L : ℤ)) :
    PrefixIn (cartridge numberText) m (3+numberTicks L) (arguments ∪ numberWrites 258 L) := by
  rintro P s rfl live placed
  obtain ⟨_, _, _, path, _⟩ := raw_number top wide len live placed
  exact path.writes

theorem program_placed (t : Text) :
    At (compileWith ctl (lowered t)) 0 (image t 0) := by
  intro i hi
  unfold image at hi ⊢
  rw [compileWith_eq_fragment, Nat.zero_add, List.getElem?_append_left hi]

/-- The halt is charged at the actual return PC. It leaves all words intact. -/
noncomputable def stop (z : LinftySVP.Algorithm.State) :=
  z.advance 1 z.pc z.mem true

theorem Call.stop_law (h : Call w P s k d W μ out) (halt : P[s.pc+d]? = some .halt) :
    run P (k+1) s = μ.map (stop ∘ out) := by
  rw [h.resume]
  change μ.bind _ = μ.bind (fun a => PMF.pure (stop (out a)))
  apply congrArg (PMF.bind μ)
  funext a
  rw [run_one, step_halt P _ (h.live a) (by rw [h.pc]; exact halt)]
  rfl

/-- The complete closed execution. Fuel may be increased after the actual
halt, and the time and peak bounds cover all supported paths. -/
structure Closed (P : LinftySVP.Algorithm.Program) (x : List Bool) (fuel T : ℕ)
    (μ : PMF α) (out : α → LinftySVP.Algorithm.State) : Prop where
  law : execute P x fuel = μ.map out
  halted : ∀ a, (out a).halted = true
  time : ∀ a, (out a).time ≤ T
  peak : ∀ a, (out a).peak ≤ 3 * (x.length + 1)^2 + 2*T

theorem Call.close {x : List Bool} (h : Call w P (init (loadBits x)) k d W μ out)
    (all : ∀ a, a ∈ μ.support) (halt : P[d]? = some .halt) :
    Closed P x (k+1) (w.unit P.length * k + 1) μ (stop ∘ out) := by
  have he := h.stop_law (by change P[0+d]? = _; rwa [Nat.zero_add])
  have clock (a) : (stop (out a)).time ≤ w.unit P.length * k + 1 :=
    Nat.add_le_add_right (h.time a |>.trans_eq (Nat.zero_add _)) 1
  refine ⟨he, fun _ => rfl, clock, fun a => ?_⟩
  have mem : stop (out a) ∈ (run P (k+1) (init (loadBits x))).support := by
    rw [he]
    exact (PMF.mem_support_map_iff ..).mpr ⟨a, all a, rfl⟩
  exact (peak_le_input_plus_twice_time _ _ _ _ mem).trans
    (Nat.add_le_add (space_loadBits_le x) (Nat.mul_le_mul_left 2 (clock a)))

theorem Closed.later {x : List Bool} {T : ℕ} (h : Closed P x k T μ out) (n : ℕ) (hn : k ≤ n) :
    execute P x n = μ.map out := by
  apply Eq.trans _ h.law
  apply run_fuel_independent _ _ hn
  change ∀ z ∈ (execute P x k).support, z.halted = true
  rw [h.law]
  intro z hz
  obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  exact h.halted a

theorem Closed.every {x : List Bool} {T : ℕ} (h : Closed P x k T μ out)
    {post : LinftySVP.Algorithm.Memory → Prop} (ok : ∀ a, post (out a).mem) :
    EveryExecution P x k T (3*(x.length+1)^2 + 2*T) post := by
  intro z hz
  rw [h.law] at hz
  obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  exact ⟨h.halted a, h.time a, h.peak a, ok a⟩

end CVPRelease.TapeRAM
