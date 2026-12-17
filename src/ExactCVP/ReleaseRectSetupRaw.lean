import ExactCVP.ReleaseRectSetupStores

/-! # From the old array regions to both physical input predicates -/
namespace CVPRelease.RectSetup

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)
open CVP.Parameters renaming block → exponent

open RecoverRows (Region Arrays)
open GroupSlice (magnitudeBits magnitudeBits_eq)

variable {p : Bank} {n a b c d q : ℕ} {m u : Memory} {W : Window}
variable {C : Twice.Cleared d n} {D : RecoverRows.Arrays n a b q}
  {R : Twice.Tables n a b c} {h : Spec.Coeff n} {H Z : Program} {s t : State}

/-- Precisely the immutable payload. The three scored tables may be
physically aliased. The two ID arrays represent independent row orders. -/
structure Payload (p : Bank) (C : Twice.Cleared d n) (D : Arrays n a b q)
    (R : Twice.Tables n a b c) (h : Spec.Coeff n) (m : Memory) : Prop where
  coeff : Edge.TableAt m p.coeff D.X
  mid : RecoverRows.IDs m p.mid D.mid
  diff : RecoverRows.IDs m p.diff D.diff
  other : Edge.TableAt m p.other R.other
  shift : Edge.RowAt m p.shift h
  x : Edge.TableAt m p.x (R.wRows C h)
  y : Edge.TableAt m p.y (R.zRows C)
  z : Edge.TableAt m p.z (R.vRows C h)

/-- The three positivity proofs are fields of R. No width bound, side, workspace,
selected index, decoder header, or candidate forms part of this input. -/
structure Raw (p : Bank) (C : Twice.Cleared d n) (D : Arrays n a b q)
    (R : Twice.Tables n a b c) (h : Spec.Coeff n) (m : Memory) : Prop where
  space : Space p n a b c d q
  ports : Ports p n a b c d m
  represents : RecoverRows.Represents D R
  data : Payload p C D R h m
  clean : Guest.Clean p.free m

theorem Payload.keep (v : Payload p C D R h m) (b : Space p n a b c d q)
    (eq : ∀ i, 265 ≤ i → i < p.free → u i = m i) : Payload p C D R h u := by
  have keep (base len : ℕ) (loc : Region p.free base len) (j : ℕ) (hj : j ∈ rg base len) :
      u j = m j := by
    have := loc.high
    have := loc.bound
    rw [mem_rg] at hj
    exact eq j (by omega) (by omega)
  exact ⟨RecoverRows.table_keep v.coeff (keep _ _ b.coeff),
    v.mid.keep (keep _ _ b.mid), v.diff.keep (keep _ _ b.diff),
    RecoverRows.table_keep v.other (keep _ _ b.other),
    fun i => (keep _ _ b.shift _ (by rw [mem_rg]; omega)).trans (v.shift i),
    RecoverRows.table_keep v.x (keep _ _ b.x), RecoverRows.table_keep v.y (keep _ _ b.y),
    RecoverRows.table_keep v.z (keep _ _ b.z)⟩

theorem Raw.keep (r : Raw p C D R h m) (fr : SameOutside writes m u) :
    Raw p C D R h u := by
  have same (i : ℕ) (hi : 265 ≤ i) := fr i (by rw [mem_writes]; omega)
  exact ⟨r.space, r.ports.keep fr, r.represents, r.data.keep r.space (fun i hi _ => same i hi),
    fun i hi => (same i (r.space.high.trans hi)).trans (r.clean i hi)⟩

/-- All width parameters are for analysis only. -/
def coeffWidth (D : Arrays n a b q) (R : Twice.Tables n a b c) (h : Spec.Coeff n) :=
  max (Incumbent.tableWidth D.X) (max (Incumbent.tableWidth R.other)
    (Incumbent.tableWidth (fun _ : Fin 1 => h)))

theorem coeff_fits (D : Arrays n a b q) (R : Twice.Tables n a b c) (h : Spec.Coeff n) :
    RecoverRows.Width D R h (coeffWidth D R h) :=
  ⟨(Incumbent.tableWidth_le _).mp (le_max_left ..),
    (Incumbent.tableWidth_le _).mp ((le_max_left ..).trans (le_max_right ..)),
    (Incumbent.tableWidth_le (fun _ : Fin 1 => h)).mp
      ((le_max_right ..).trans (le_max_right ..)) 0⟩

def rowWidth (C : Twice.Cleared d n) (R : Twice.Tables n a b c) (h : Spec.Coeff n) :=
  Incumbent.rowWidth (R.input C h)

theorem rows_fit (C : Twice.Cleared d n) (R : Twice.Tables n a b c) (h : Spec.Coeff n) :
    FullTile.Bounds (rowWidth C R h) (R.input C h) := by
  have r := Incumbent.row_fit (R.input C h)
  exact ⟨r.x, r.y, r.z⟩

/-- Includes dimensions whose corresponding table can have stride zero. -/
def sizeBound (p : Bank) (n a b c d : ℕ) :=
  magnitudeBits (ceiling p n a b c d) + exponent n + 1

theorem sizes (p : Bank) (n a b c d : ℕ) :
    FullTile.Sizes a b c (p.free+n) (2^exponent n) d (sizeBound p n a b c d) := by
  rw [sizeBound, magnitudeBits_eq, ceiling]
  constructor
  all_goals first
    | rw [Nat.size_pow]; omega
    | exact (Nat.size_le_size (by omega)).trans (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))

theorem Raw.ready (r : Raw p C D R h m) (pub : Published p n a b c d m) :
    RecoverRows.Ready p.decoder (p.free+n) (coeffWidth D R h) D R h m :=
  ⟨r.space.decoder, coeff_fits D R h, r.represents, pub.header, r.data.coeff, r.data.mid,
    r.data.diff, r.data.other, r.data.shift⟩

theorem Raw.sources (r : Raw p C D R h m) :
    ScheduleRAM.Sources (p.search n) (R.input C h) m :=
  ⟨r.space.layout, r.data.x, r.data.y, r.data.z,
    fun j hj => r.clean j ((Nat.le_add_right ..).trans hj)⟩

abbrev Start (p : Bank) (C : Twice.Cleared d n) (D : Arrays n a b q)
    (R : Twice.Tables n a b c) (h : Spec.Coeff n) (s : State) :=
  RecoverRows.Start (p.search n) (rowWidth C R h) (sizeBound p n a b c d) C p.decoder
    (coeffWidth D R h) D R h s

theorem start (r : Raw p C D R h s.mem) (pub : Published p n a b c d s.mem)
    (live : s.halted = false) (well : WellFormed s) : Start p C D R h s :=
  ⟨⟨pub.inputs, r.sources, rows_fit C R h, sizes .., live, well⟩,
    r.ready pub, r.space.protectedRows⟩

/-- The window can be widened freely under the displayed room bounds. -/
theorem runs (r : Raw p C D R h m) (room : Room W p n a b c d) :
    Runs W text m (ticks n) writes (fun u =>
      Published p n a b c d u ∧ Raw p C D R h u ∧
      RecoverRows.Ready p.decoder (p.free+n) (coeffWidth D R h) D R h u ∧
      ScheduleRAM.Sources (p.search n) (R.input C h) u) := by
  obtain ⟨u, path, pub⟩ := exact_run r.space room r.ports
  have out := r.keep path.frame
  exact path.runs ⟨pub, out, out.ready pub, out.sources⟩

#print axioms coeffWidth
#print axioms rowWidth
#print axioms sizeBound
#print axioms Raw.keep
#print axioms start
#print axioms runs

end CVPRelease.RectSetup
