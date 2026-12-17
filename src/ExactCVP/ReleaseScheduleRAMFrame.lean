import ExactCVP.ReleaseScheduleRAMEpilogue

/-! # Prefix preservation and the two external frame interfaces

The saved inputs and counters occupy neither the FullTile pointer words
120–124 nor any part of the signed solver's work area.
-/
namespace CVPRelease.ScheduleRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open FullTile (Locations)
open Split (BlockId)

variable {a b c d T w i j f n B : ℕ} {m u v : Memory} {l : Locations}
  {H : Program} {s t z : State} {g : BlockId a b c T}

/-- The complete state needed between visits, also valid at exhaustion. -/
structure Cursor (l : Locations) (a b c d T i : ℕ) (m : Memory) : Prop where
  input : Inputs l a b c d T m
  saved : Saved l a b c d T m
  cur : Current a b c T i m

theorem Started.cursor (x : Started l a b c d T m) : Cursor l a b c d T 0 m :=
  ⟨x.input,x.saved,x.active.cur⟩

theorem Cursor.after_header (x : Cursor l a b c d T i m)
    (fr : SameOutside headerWrites m u) : Cursor l a b c d T i u :=
  ⟨x.input.after_header fr,x.saved.after_header fr,
    x.cur.keep (fun k lo hi => fr k (by rw [mem_headerWrites]; omega))⟩

theorem Advanced.cursor (e : Advanced a b c T i f m u) (x : Cursor l a b c d T i m) :
    Cursor {l with pad := f} a b c d T (i+1) u :=
  ⟨e.inputs x.input,e.saved x.saved,e.cur⟩

/-- Preserved even at intermediate ticks of both per-visit fragments. -/
structure Protected (m u : Memory) : Prop where
  lengths : ∀ k, 100 ≤ k → k ≤ 104 → u k = m k
  sources : ∀ k, 108 ≤ k → k ≤ 110 → u k = m k
  saved : ∀ k, 130 ≤ k → k ≤ 137 → u k = m k
  incumbent : ∀ k, 141 ≤ k → k ≤ 145 → u k = m k
  constants : ∀ k, 152 ≤ k → k ≤ 159 → u k = m k
  high : ∀ k, 160 ≤ k → u k = m k

theorem header_protected (fr : SameOutside headerWrites m u) : Protected m u := by
  constructor <;> intros <;> apply fr <;> rw [mem_headerWrites] <;> omega

theorem epilogue_protected (fr : SameOutside epilogueWrites m u) : Protected m u := by
  constructor <;> intros <;> apply fr <;> rw [mem_epilogueWrites] <;> omega

theorem Return.header_prefix (r : Return H headerOps B n headerWrites s t)
    (hj : j ≤ n) (hz : z ∈ (run H j s).support) :
    Protected s.mem z.mem ∧ z.mem 111 = s.mem 111 ∧
      (∀ k, 150 ≤ k → k ≤ 159 → z.mem k = s.mem k) := by
  have fr := r.prefix_frame hj hz
  exact ⟨header_protected fr,fr _ (by decide),fun k lo hi => fr k (by rw [mem_headerWrites]; omega)⟩

theorem Return.epilogue_prefix (r : Return H epilogueOps B n epilogueWrites s t)
    (hj : j ≤ n) (hz : z ∈ (run H j s).support) :
    Protected s.mem z.mem ∧ z.mem 220 = s.mem 220 ∧
      (∀ k, 105 ≤ k → k ≤ 107 → z.mem k = s.mem k) ∧
      (∀ k, 138 ≤ k → k ≤ 140 → z.mem k = s.mem k) := by
  have fr := r.prefix_frame hj hz
  refine ⟨epilogue_protected fr,fr _ (by decide),?_,?_⟩ <;>
    intro k lo hi <;> exact fr k (by rw [mem_epilogueWrites]; omega)

theorem Return.prologue_prefix (r : Return H prologueOps B n prologueWrites s t)
    (hj : j ≤ n) (hz : z ∈ (run H j s).support) :
    (∀ k, 100 ≤ k → k ≤ 129 → z.mem k = s.mem k) ∧
    (∀ k, 142 ≤ k → k ≤ 149 → z.mem k = s.mem k) ∧
    (∀ k, 157 ≤ k → z.mem k = s.mem k) := by
  have fr := r.prefix_frame hj hz
  refine ⟨?_,?_,?_⟩ <;> intros <;> apply fr <;> rw [mem_prologueWrites] <;> omega

/-- The exact intervals of interest across a tile call and a signed call.
There is deliberately a gap containing 120–124. -/
def Parked (m u : Memory) : Prop :=
  ∀ k, (100 ≤ k ∧ k ≤ 111 ∨ 130 ≤ k ∧ k ≤ 159) → u k = m k

theorem Parked.trans (p : Parked m u) (q : Parked u v) : Parked m v :=
  fun k hk => (q k hk).trans (p k hk)

theorem Parked.cursor (p : Parked m u) (x : Cursor l a b c d T i m) : Cursor l a b c d T i u :=
  ⟨x.input.keep (fun k hk => p k (by omega)),x.saved.keep (fun k lo hi => p k (by omega)),
    x.cur.keep (fun k lo hi => p k (by omega))⟩

theorem Parked.visit (p : Parked m u) (x : Visit i g m) : Visit i g u := by
  have act := x.active.keep (u := u) (fun k lo hi => p k (by omega))
  refine ⟨act,x.block.keep (fun k hk => p k (by omega)),?_,?_⟩
  · rw [p 151 (by decide)]
    exact x.rest.suffix_eq
  · rw [p 150 (by decide)]
    exact x.rest.length

theorem fullTile_parked {pad : ℕ} (high : 258 ≤ pad)
    (fr : SameOutside (FullTile.writes pad T d) m u) : Parked m u := by
  intro k hk
  exact fr k (by rw [FullTile.mem_writes]; omega)

theorem fullTile_prefix {J : Split.IntInput a b c d}
    (r : FullTile.Return H s t l w J g) (hj : j ≤ FullTile.ticks T d)
    (hz : z ∈ (run H j s).support) : Parked s.mem z.mem :=
  fullTile_parked r.entry.layout.high (r.prefix_frame hj hz).1

theorem signed_parked {base N height : ℕ} (high : 258 ≤ base)
    (fr : SameOutside (SignedRAM.writes base N height) m u) : Parked m u := by
  have := Dock.base_le_dst base N
  have := Dock.dst_lt_p base N height
  intro k hk
  apply fr
  simp only [SignedRAM.writes,Dock.mem_writes,Cycle.writes,Cycle.allowance,Finset.mem_union,
    VoteEnter.mem_allowance,WalkAdvance.mem_writes,WalkFinish.mem_writes,WalkInit.mem_writes,
    Repeat.mem_scratch]
  omega

theorem bank_high (base N height : ℕ) : base < Dock.bank base N height :=
  (lt_of_le_of_lt (Dock.base_le_dst base N) (Dock.dst_lt_p base N height)).trans_le
    (Dock.p_le_bank ..)

#print axioms Return.prologue_prefix
#print axioms Return.header_prefix
#print axioms Return.epilogue_prefix
#print axioms fullTile_prefix
#print axioms signed_parked

end CVPRelease.ScheduleRAM
