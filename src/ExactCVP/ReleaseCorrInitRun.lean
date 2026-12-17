import ExactCVP.ReleaseCorrInitTransfer

/-! # Installing the complete call site and replacing an individual point -/

namespace CVPRelease.CorrInit

open LinftySVP.Algorithm (Program State Memory run bits space WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun RowAt Observed Log)
open Correction (count)

open Config (desc coeff cp up layout)

variable {m n N src : ℕ} {p : Config} {u v : Memory}
  {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ} {c x : Fin n → ℤ} {us : List (Fin n → ℤ)}

def initLog (p : Config) (m n N : ℕ) : Log :=
  List.replicate 16 none ++ (transferLog true 18 (p.desc N) (values p m n N) ++
    transferLog false 0 (p.up n) (0 : Fin n → ℤ))

theorem initLog_length (p : Config) (m n N : ℕ) : (initLog p m n N).length = initTicks n := by
  simp only [initLog, List.length_append, List.length_replicate, transferLog_length, initTicks]

/-- All states of the two loops are covered by the same write set.
Neither the scores nor either control word in the gap needs initialization. -/
theorem init_exact (h : Entry p B t c us u) :
    (∃ z, ExactRun (p.window m) initText u z (initTicks n) (initWrites p (count us) n) ∧
      Installed p B t c us z) ∧ Observed initText u (initLog p m n (count us)) := by
  let N := count us
  have s : Space p m n N := h.space
  have bounds := s.bounds
  obtain ⟨⟨a, head, reg⟩, first⟩ := header_exact h.space h.ports
  obtain ⟨⟨b, backup, stored⟩, second⟩ := backup_exact s reg
  have keep : Registers p m n N b := reg.keep fun i lo hi =>
    backup.frame i (by rw [mem_rowWrites]; omega)
  obtain ⟨⟨z, fill, zero⟩, third⟩ := fill_exact (W := p.window m) (dst := p.up n)
    (by omega) (bounds.2.2.2.le.trans s.limit.2.1) keep.header.cols keep.moves
  have final : Registers p m n N z :=
    keep.keep fun i lo hi => fill.frame i (by rw [mem_rowWrites]; omega)
  have saved : RowAt z (p.desc N) (values p m n N) :=
    fun i => (fill.frame _ (by rw [mem_rowWrites]; omega)).trans (stored i)
  have path : ExactRun (p.window m) initText u z (initTicks n) (initWrites p N n) :=
    (head.enlarge Finset.subset_union_left).seq
      ((backup.enlarge (Finset.subset_union_left.trans Finset.subset_union_right)).seq
        (fill.enlarge (Finset.subset_union_right.trans Finset.subset_union_right)))
  exact ⟨⟨z, path, installed s (s.keepData h.data path.frame) final saved zero⟩,
    first.seq head rfl (second.seq backup (transferLog_length ..) third)⟩

theorem init_run (h : Entry p B t c us u) :
    Runs (p.window m) initText u (initTicks n) (initWrites p (count us) n)
      (Installed p B t c us) := by
  obtain ⟨z, path, post⟩ := (init_exact h).1
  exact path.runs post

/-- A writer need only provide the new point and its frame. All proofs
about the old data use the actual resident correction invariant. -/
theorem Installed.replaced (h : Installed p B t c us u)
    (fr : SameOutside (rowWrites (p.cp (count us) n) n) u v)
    (row : RowAt v (p.cp (count us) n) x) :
    Correction.Replaced B t x us (p.layout (count us) n) p.base
      (p.cp (count us) n) (p.up n) u v := by
  have bounds := h.space.bounds
  have mat := h.space.matrix
  have tar := h.space.target
  have data := h.ready.input.source
  refine ⟨fun i hi hj => fr _ (by rw [mem_rowWrites]; omega), ?_, ?_, ?_, row, ?_⟩
  · intro j hj
    apply fr
    rw [mem_rowWrites]
    unfold desc at bounds
    omega
  · intro i j
    refine (fr _ ?_).trans (data.matrix i j)
    simp only [mem_rowWrites, layout]
    omega
  · intro i
    refine (fr _ ?_).trans (data.target i)
    simp only [mem_rowWrites, layout]
    omega
  · exact fun i _ j => fr _ (by rw [mem_rowWrites]; omega)

theorem Installed.update (h : Installed p B t c us u)
    (fr : SameOutside (rowWrites (p.cp (count us) n) n) u v)
    (row : RowAt v (p.cp (count us) n) x) : Installed p B t x us v := by
  have := h.space.bounds
  exact ⟨h.space, h.ready.replace (h.replaced fr row),
    (fr 28 (by rw [mem_rowWrites]; omega)).trans h.cap, h.room⟩

/-- Only the largest magnitude of the new vector is charged as payload. -/
def rowWidth (x : Fin n → ℤ) := Finset.univ.sup fun i => bits (x i)

def copyWindow (src dst : ℕ) (x : Fin n → ℤ) : Window :=
  ⟨258, max (src+n) (dst+n), rowWidth x, by decide⟩

/-- In particular a previous candidate row, a move, or an earlier high
buffer is a legal source. There is no restriction on the vector's signs. -/
structure Replacement (p : Config) (N src : ℕ) (x : Fin n → ℤ) (u : Memory) : Prop where
  pointer : u 108 = ↑src
  source : RowAt u src x
  apart : ∀ i : Fin n, src+i.val ∉ rowWrites (p.cp N n) n

theorem Replacement.high (ptr : u 108 = ↑src) (data : RowAt u src x)
    (lo : 256 < src) (apart : src+n ≤ p.cp N n ∨ p.cp N n+n ≤ src) :
    Replacement p N src x u :=
  ⟨ptr, data, fun i => by rw [mem_rowWrites]; omega⟩

theorem replace_exact (h : Installed p B t c us u) (r : Replacement p (count us) src x u) :
    let dst := p.cp (count us) n
    (∃ z, ExactRun (copyWindow src dst x) replaceText u z (replaceTicks n) (rowWrites dst n) ∧
      Installed p B t x us z ∧ Correction.Replaced B t x us (p.layout (count us) n)
        p.base dst (p.up n) u z) ∧ Observed replaceText u (transferLog true src dst x) := by
  intro dst
  have bound := h.space.bounds
  have region : Region (copyWindow src dst x) true src dst n :=
    ⟨by unfold dst; omega, le_max_right .., le_max_left .., fun _ => r.apart⟩
  obtain ⟨⟨z, path, row⟩, log⟩ := copy_exact region h.ready.input.source.header.cols
    h.ready.input.source.pointAddr r.pointer r.source
    (fun i => data_word (w := copyWindow src dst x)
      (Finset.le_sup (f := fun j => bits (x j)) (Finset.mem_univ i)))
  exact ⟨⟨z, path, h.update path.frame row, h.replaced path.frame row⟩, log⟩

theorem replace_run (h : Installed p B t c us u) (r : Replacement p (count us) src x u) :
    let dst := p.cp (count us) n
    Runs (copyWindow src dst x) replaceText u (replaceTicks n) (rowWrites dst n)
      (Installed p B t x us) := by
  obtain ⟨_, path, post, _⟩ := (replace_exact h r).1
  exact path.runs post

/-- The writer contract in the exact form used by Correction.Called.then_call. -/
theorem replace_writer (h : Installed p B t c us u) (r : Replacement p (count us) src x u) :
    let dst := p.cp (count us) n
    Runs (copyWindow src dst x) replaceText u (replaceTicks n) (rowWrites dst n)
      (Correction.Replaced B t x us (p.layout (count us) n) p.base dst (p.up n) u) := by
  obtain ⟨_, path, _, post⟩ := (replace_exact h r).1
  exact path.runs post

#print axioms init_exact
#print axioms init_run
#print axioms Installed.update
#print axioms replace_exact
#print axioms replace_run
#print axioms replace_writer

end CVPRelease.CorrInit
