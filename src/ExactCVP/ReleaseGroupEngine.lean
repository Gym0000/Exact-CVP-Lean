import ExactCVP.ReleaseGroupEntry

/-!
# The entry and the entire stopped-law calculation for one orientation

Only the local paid transitions for one resident group are parameters of
the composition. The initial failure is an actual transfer. Its clock and
the cost of all earlier successful debits on a late failure are retained.
-/
namespace CVPRelease.GroupEngine
open LinftySVP.Algorithm (Program State Memory WellFormed)
open CVPRelease.GroupGate (Data Input)
open FlagImage (Local Stage)
open Spec (Basis Coeff)
open Edge (Fits RowAt rowView)
open GroupEntry (Entry Miss)
open OnlineLimit (Cursor engine)
open TileRows (hashPairs chosen)

structure Budget where
  group : ℕ
  tile : ℕ
  finish : ℕ
  width : ℕ
  growth : ℕ

def OutputRow (n w f : ℕ) (u : Memory) : Option (Coeff n) → Prop
  | none => u 183 = 0 ∧ u 184 = 0 ∧ u 185 = 0
  | some x => u 183 = 1 ∧ ∃ p : ℕ, u 184 = (p:ℤ) ∧ 265 ≤ p ∧ p+n ≤ f ∧
      RowAt u p x ∧ Fits w x

structure Output (D : Data m n) (s : State) (pc : ℕ) (b : Budget)
    (x : Option (Coeff n)) (z : State) : Prop where
  dest : z.pc = pc
  live : z.halted = false
  prior : ∀ i, 265 ≤ i → i < D.p → z.mem i = s.mem i
  row : ∃ f : ℕ, z.mem 173 = (f:ℤ) ∧ D.p ≤ f ∧ f ≤ D.p+b.growth ∧
    Guest.Clean f z.mem ∧ OutputRow n b.width f z.mem x

def read (n : ℕ) (u : Memory) :=
  if 0 < u 183 then some (rowView u (u 184).toNat n) else none

def reserve (D : Data m n) (b : Budget) := 2*D.Q*b.group + D.Q*b.tile + b.finish

def price (D : Data m n) (H : Program) (s : State) (pc : ℕ) (b : Budget) :=
  GroupEntry.pre D H s + GroupEntry.overhead D s.pc pc + reserve D b

variable {m n pc : ℕ} {D : Data m n} {a : D.Draw} {H Z : Program} {s z : State}
    {A : Basis m n} {t t₁ t₂ : Fin m → ℚ} {b : Budget} {x : Option (Coeff n)} {T : ℕ → ℕ}

theorem Output.read_row (h : Output D s pc b x z) : read n z.mem = x := by
  obtain ⟨f,_,_,_,_,row⟩ := h.row
  cases x with
  | none => simp [read,row.1]
  | some x =>
    obtain ⟨flag,p,ptr,_,_,data,_⟩ := row
    have r : rowView z.mem p n = x := funext data
    simp [read,flag,ptr,r]

theorem miss (h : Input D s.mem) (fresh : Guest.Clean D.p s.mem)
    (room : GroupAbort.stop D ≤ D.p+b.growth) (no : Miss D H s pc a z) :
    Output D s pc b none z := by
  obtain ⟨v,k,o,r⟩ := no.history
  have first := D.past
  exact ⟨r.pc,no.live,fun i hi lt => no.high i (by omega) (.inl lt),
    GroupAbort.stop D,r.free,by unfold GroupAbort.stop;omega,room,no.clean h.layout fresh,
    r.miss,r.row,r.key⟩

/-- The three cases are first-order local contracts. The initial cursor
must be produced by the same physical entry. -/
def Needed (D : Data m n) (H Z : Program) (T : ℕ → ℕ)
    (A : Basis m n) (t t₁ t₂ : Fin m → ℚ) (s : State) (pc : ℕ) (b : Budget) :=
  ∀ a : D.Draw, ∀ z, Entry D H s a z → WellFormed z →
    let raw := hashPairs a D.xs
    ∃ I : Cursor n,
      (engine H Z D.c T A t t₁ t₂ D.shift D.ys raw b.group b.tile b.finish I
        (Output D s pc b)).Cases ∧ I (chosen raw) (D.Q-D.total a) none z

theorem after (h : Input D s.mem) (fresh : Guest.Clean D.p s.mem)
    (room : GroupAbort.stop D ≤ D.p+b.growth)
    (task : Needed D H Z T A t t₁ t₂ s pc b) (wf : WellFormed z)
    (r : GroupEntry.Routed D H s pc a z) :
    ∃ μ, Stage H z (reserve D b)
      (DenseCoeff.onDrawWith D.c A t t₁ t₂ D.shift D.xs D.ys (DenseCoeff.interpret n Z T) a)
      (Output D s pc b) μ := by
  rcases r with e|e
  · obtain ⟨I,cases,init⟩ := task a z e wf
    obtain ⟨μ,stage⟩ := OnlineLimit.groups H Z D.c T A t t₁ t₂ D.shift D.xs D.ys a z
      b.group b.tile b.finish I (Output D s pc b) e.ok cases init
    exact ⟨μ,SearchFork.weaken stage (Nat.add_le_add_right (Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (D.fits a e.ok)))
      (Nat.mul_le_mul_right _ (Nat.sub_le ..))) _)⟩
  · rw [← OnlineLimit.onDraw,OnlineLimit.online]
    rw [ite_eq_right e.bad]
    have still : Local H z z (reserve D b) :=
      ⟨⟨0,Nat.zero_le _,rfl⟩,Nat.le_add_right ..,e.live⟩
    exact Stage.point still _ (miss h fresh room e)

theorem execute (h : Input D s.mem) (fresh : Guest.Clean D.p s.mem)
    (live : s.halted = false) (wf : WellFormed s)
    (site : Guest.Placed H s.pc (GroupEntry.program pc s.pc))
    (room : GroupAbort.stop D ≤ D.p+b.growth)
    (task : Needed D H Z T A t t₁ t₂ s pc b) :
    ∃ μ, Stage H s (price D H s pc b)
      (DenseCoeff.law D.c A t t₁ t₂ D.shift D.xs D.ys Z T)
      (Output D s pc b) μ ∧ μ.map (fun y => read n y.state.mem) =
        DenseCoeff.law D.c A t t₁ t₂ D.shift D.xs D.ys Z T := by
  obtain ⟨ν,run⟩ := GroupEntry.execute h live site
  have eq : DenseCoeff.law D.c A t t₁ t₂ D.shift D.xs D.ys Z T =
      (Truncate.uniform D.Draw).bind
        (DenseCoeff.onDrawWith D.c A t t₁ t₂ D.shift D.xs D.ys (DenseCoeff.interpret n Z T)) := by
    unfold DenseCoeff.law DenseCoeff.runWith
    rw [Nat.log2_eq_log_two,← Truncate.readDraw_uniform,PMF.bind_map]
    rfl
  rw [eq]
  obtain ⟨μ,done⟩ := run.follow
    (DenseCoeff.onDrawWith D.c A t t₁ t₂ D.shift D.xs D.ys (DenseCoeff.interpret n Z T))
    (after:=Output D s pc b) (c:=reserve D b)
    (fun y hy r => after h fresh room task
      (Verdict.run_wellFormed H _ wf (run.segment.physical y hy)) r)
  refine ⟨μ,done,?_⟩
  rw [← done.law]
  rw [PMF.map,PMF.map]
  exact Flow.bind_on fun y hy => congrArg PMF.pure (done.post y hy).1.read_row

#print axioms read
#print axioms Output.read_row
#print axioms after
#print axioms execute
end CVPRelease.GroupEngine
