import ExactCVP.ReleaseNetFrontText

/-! # Slices of the original tagged tape -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.NetFront
open NetTape (Bits Tape binBits unpack)

variable {w : Window} {m z : LinftySVP.Algorithm.Memory} {p n H k l : ℕ} {x : Tape n H}

def modPtr (p H : ℕ) := p + binBits H + binBits H
def resPtr (p H : ℕ) := modPtr p H + (H + 16)
def signPtr (p n H : ℕ) := resPtr p H + Residue.budget n H 1

theorem end_eq (p n H : ℕ) :
    signPtr p n H + (H+1) = p + NetTape.length n H := by
  unfold signPtr resPtr modPtr NetTape.length
  omega

def firstBits (x : Tape n H) : Bits (binBits H) :=
  (NetTape.split (binBits H) (binBits H + ((H+16) + (Residue.budget n H 1 + (H+1)))) x).1

def secondBits (x : Tape n H) : Bits (binBits H) :=
  (NetTape.split (binBits H) ((H+16) + (Residue.budget n H 1 + (H+1)))
    (NetTape.split (binBits H) (binBits H + ((H+16) + (Residue.budget n H 1 + (H+1)))) x).2).1

def u (x : Tape n H) := (unpack n H x).1.val
def v (x : Tape n H) := (unpack n H x).2.1.val
def offsetBlock (x : Tape n H) := (unpack n H x).2.2.1
def residueBlock (x : Tape n H) := (unpack n H x).2.2.2.1
def signedBlock (x : Tape n H) := (unpack n H x).2.2.2.2
def sign (x : Tape n H) := signedBlock x Weights.Pure.first
def magnitude (x : Tape n H) : Bits H := fun i => signedBlock x i.succ

def modulus (x : Tape n H) :=
  Range.candidate (u x + 16) (NetTape.offset (u x + 16) (offsetBlock x))
def multiplier (x : Tape n H) :=
  Range.signedCandidate (v x) (NetTape.signed (v x) (signedBlock x))

theorem u_word (x : Tape n H) : u x = (NetTape.word (firstBits x)).val := rfl
theorem v_word (x : Tape n H) : v x = (NetTape.word (secondBits x)).val := rfl

theorem word_width (a : Bits k) : (NetTape.word a).val.size ≤ k :=
  Nat.size_le.mpr (NetTape.word a).isLt

theorem candidate_width (d : Fin (Nat.pow 2 k)) : (Range.candidate k d).size ≤ k+1 := by
  apply Nat.size_le.mpr
  rw [pow_succ']
  exact (Finset.mem_Ico.mp (Range.candidate_mem k d)).2

/-- Physical residency and separation travel together when a tape is split. -/
structure Region (w : Window) (m : LinftySVP.Algorithm.Memory) (p : ℕ) (a : Bits k) : Prop where
  fit : p+k ≤ w.hi
  away : ∀ j < k, p+j ∉ writes
  data : TapeRAM.Resident m p a

variable {a : Bits k}

theorem Region.frame (r : Region w m p a) (fr : SameOutside writes m z) :
    Region w z p a :=
  ⟨r.fit, r.away, fun i => (fr _ (r.away _ i.isLt)).trans (r.data i)⟩

theorem Region.split {a : Bits (k+l)} (r : Region w m p a) :
    Region w m p (NetTape.split k l a).1 ∧ Region w m (p+k) (NetTape.split k l a).2 := by
  have := r.fit
  refine ⟨⟨by omega, fun j hj => r.away j (by omega), fun i => r.data (i.castAdd l)⟩,
    by omega, ?_, ?_⟩
  · intro j hj
    rw [Nat.add_assoc]
    exact r.away _ (by omega)
  · intro i
    rw [Nat.add_assoc]
    exact r.data (i.natAdd k)

theorem Region.take (r : Region w m p a) (le : l ≤ k) :
    Region w m p (Residue.prefixBits l a) := by
  rw [Residue.prefixBits_eq le]
  exact ⟨(Nat.add_le_add_left le p).trans r.fit, fun _ hj => r.away _ (hj.trans_le le),
    fun i => r.data (Fin.castLE le i)⟩

theorem Region.tail {a : Bits (k+1)} (r : Region w m p a) :
    Region w m (p+1) (fun i : Fin k => a i.succ) := by
  have := r.fit
  refine ⟨by omega, ?_, ?_⟩
  · intro j hj
    rw [Nat.add_assoc]
    exact r.away _ (by omega)
  · intro i
    rw [Nat.add_assoc, Nat.add_comm 1]
    exact r.data i.succ

theorem Region.bounds (r : Region w m p a) (room : 256 < w.hi)
    (wide : k ≤ w.width) : Draw.Bounds w p (List.ofFn a).length := by
  rw [List.length_ofFn]
  refine ⟨room, r.fit, Finset.disjoint_left.mpr ?_, wide.trans (by simp only [Window.env]; omega)⟩
  intro d hd h
  rw [mem_rg] at h
  have away := r.away (d-p) (by omega)
  rw [Nat.add_sub_of_le h.1] at away
  exact away (draw_writes hd)

/-- All five blocks, including the full reservation for the later residue draw. -/
structure Regions (w : Window) (m : LinftySVP.Algorithm.Memory) (p : ℕ) (x : Tape n H) : Prop where
  first : Region w m p (firstBits x)
  second : Region w m (p + binBits H) (secondBits x)
  offset : Region w m (modPtr p H) (offsetBlock x)
  residue : Region w m (resPtr p H) (residueBlock x)
  signed : Region w m (signPtr p n H) (signedBlock x)

theorem Entry.regions (e : Entry m p x) (b : Bounds w p n H) : Regions w m p x := by
  have r : Region w m p x := ⟨b.fit, b.away, e.tape⟩
  obtain ⟨f, g⟩ := Region.split (k := binBits H)
    (l := binBits H + ((H + 16) + (Residue.budget n H 1 + (H+1)))) r
  obtain ⟨h, i⟩ := g.split
  obtain ⟨j, t⟩ := i.split
  obtain ⟨d, s⟩ := t.split
  exact ⟨f, h, j, d, s⟩

theorem Bounds.rank_le (b : Bounds w p n H) : n ≤ w.hi := by
  have fit := b.fit
  rw [NetTape.length_eq] at fit
  have := Nat.le_mul_of_pos_right n (by omega : 0 < H+17)
  omega

theorem Bounds.height_le (b : Bounds w p n H) : H + 17 ≤ w.hi := by
  have fit := b.fit
  unfold NetTape.length at fit
  omega

theorem Bounds.roomBits (b : Bounds w p n H) : H + 17 ≤ (w.env 0).width :=
  b.wide.trans (by simp only [Window.env]; omega)

/-- Common packer contract with the big-endian value and physical read order. -/
theorem pack_path (room : 256 < w.hi) (r : Region w m p a) (wide : k ≤ w.width)
    (base : m 200 = (p : ℤ)) (len : m 201 = (k : ℤ)) :
    ∃ z, Ticket.Path w Draw.writes Draw.packText m z (Draw.ticks k)
        (PickTicket.tagReads p (List.ofFn a)) ∧
      z 20 = ((NetTape.word a).val : ℤ) ∧ z 21 = ((p+k : ℕ) : ℤ) ∧ z 22 = 0 ∧ z 23 = 1 := by
  obtain ⟨z, f, out⟩ := PickTicket.pack_path (r.bounds room wide)
    (Draw.InputAt.ofFn base len (Draw.tagged_ofFn_iff.mpr r.data))
  rw [List.length_ofFn] at f
  have val := out.value
  rw [PickTicket.pack_word] at val
  exact ⟨z, f, val, by simpa only [List.length_ofFn] using out.cursor, out.empty, out.one⟩

#print axioms Entry.regions
#print axioms pack_path
end CVPRelease.NetFront
