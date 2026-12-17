import ExactCVP.ReleaseGroupOrderResult

/-!
# Placement, transient writes and real time

The caller can keep a common machine window or use the explicit local
window below. The latter prices only the actual pointer extents, code
placement and required operand widths.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.GroupOrder
open Slots (home)
open StableLast (Area lastIDs)

variable {w : Window} {u src dst tab stop out b k : ℕ} {f : Fin u → ℕ}
variable {m v z : Memory} {i : Fin u} {xs ys : List (Fin u)}

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

variable {g j L : ℕ} {s : State} {P : Program}

theorem keys_frame (lay : Layout w src dst tab stop out u b) (le : g ≤ u)
    (fr : SameOutside (writes dst tab stop out u g) m v) (keys : KeysAt m src f) :
    KeysAt v src f := by
  have hi := lay.base.table.high
  have ds := lay.base.workSep
  have ts := lay.base.destSep
  have ss := lay.keyStop
  have os := lay.keyOut
  unfold apart at ds ts ss os
  intro i
  exact (fr _ (by rw [mem_writes]; omega)).trans (keys i)

theorem unused (lay : Layout w src dst tab stop out u b)
    (fr : SameOutside (writes dst tab stop out u g) m v) (lo : 2*g ≤ j) (hi : j < 2*u) :
    v (out+j) = m (out+j) := by
  have high := lay.dest.high
  have ds := lay.idOut
  have ts := lay.tabOut
  have ss := lay.stopOut
  unfold apart at ds ts ss
  exact fr _ (by rw [mem_writes]; omega)

/-- The assertions are simultaneous on every intermediate state, including
the initial and returning states. -/
def Preserved (P : Program) (s : State) (src out : ℕ) (f : Fin u → ℕ) (k : ℕ) : Prop :=
  ∀ j ≤ k, ∀ v ∈ (run P j s).support, KeysAt v.mem src f ∧
    ∀ a, 2*(lastIDs f).length ≤ a → a < 2*u → v.mem (out+a) = s.mem (out+a)

theorem preserved (lay : Layout w src dst tab stop out u b) (keys : KeysAt s.mem src f)
    (pre : WritePrefix P s k (writes dst tab stop out u (lastIDs f).length)) :
    Preserved P s src out f k := by
  intro j hj v hv
  have fr := pre.frame j hj v hv
  exact ⟨keys_frame lay (StableLast.lastIDs_length f) fr keys,fun _ lo hi => unused lay fr lo hi⟩

/-- At an arbitrary live PC, get the actual execution, instruction and
time bounds, return PC, frame, PrefixIn and WritePrefix with one step count. -/
theorem groupOrder_placed (lay : Layout w src dst tab stop out u b) (bound : ∀ i, f i < 2^b)
    (input : Input s.mem src dst tab stop out b f) (live : s.halted = false)
    (atPC : At P s.pc (fragment ctl (lowered groupOrder) s.pc))
    (limit : s.pc+(lowered groupOrder).size ≤ L) :
    ∃ z k, Groups.Returned w L P s groupOrder (ticks u b)
      (writes dst tab stop out u (lastIDs f).length) (Result src dst tab stop out b f) z k ∧
      Preserved P s src out f k := by
  obtain ⟨z,k,r⟩ := Groups.placed (groupOrder_run lay bound input) live atPC limit
  exact ⟨z,k,r,preserved lay input.keys r.writes⟩

/-- The five endpoints, including the exclusive end of the pair buffer. -/
def top (src dst tab stop out u : ℕ) :=
  max (max (src+u) (dst+u)) (max (tab+u) (max (stop+u) (out+2*u)))

def meter (hi u b : ℕ) : Window := ⟨258, hi, StableLast.wordBits u b, by decide⟩

theorem meter_width (hi u b : ℕ) :
    StableLast.wordBits u b ≤ ((meter hi u b).env 0).width := by
  simp only [meter, Window.env]
  omega

/-- The spatial hypotheses without a supplied window. Even the two
slots that store a descriptor may initially have arbitrary values. -/
structure Regions (src dst tab stop out u : ℕ) : Prop where
  source : 256 < src
  stream : 256 < dst
  table : 256 < tab
  scratch : 256 < stop
  dest : 256 < out
  keyId : apart src u dst u
  keyTab : apart src u tab u
  idTab : apart dst u tab u
  keyStop : apart src u stop u
  idStop : apart dst u stop u
  tabStop : apart tab u stop u
  keyOut : apart src u out (2*u)
  idOut : apart dst u out (2*u)
  tabOut : apart tab u out (2*u)
  stopOut : apart stop u out (2*u)

theorem Regions.adjacent (high : 256 < src) (u : ℕ) :
    Regions src (src+u) (src+2*u) (src+3*u) (src+4*u) u :=
  ⟨high,by omega,by omega,by omega,by omega,Or.inl le_rfl,Or.inl (by omega),Or.inl (by omega),
    Or.inl (by omega),Or.inl (by omega),Or.inl (by omega),Or.inl (by omega),
    Or.inl (by omega),Or.inl (by omega),Or.inl (by omega)⟩

theorem Regions.layout (r : Regions src dst tab stop out u) (b : ℕ) :
    Layout (meter (top src dst tab stop out u) u b) src dst tab stop out u b := by
  refine ⟨⟨⟨r.source, ?_⟩,⟨⟨r.stream, ?_⟩,⟨r.table, ?_⟩,r.idTab⟩,r.keyId,r.keyTab,
    meter_width ..⟩, ⟨r.scratch, ?_⟩, ⟨r.dest, ?_⟩, r.keyStop,r.idStop,r.tabStop,
    r.keyOut,r.idOut,r.tabOut,r.stopOut⟩ <;> simp only [meter,top] <;> omega

theorem Layout.regions (lay : Layout w src dst tab stop out u b) :
    Regions src dst tab stop out u :=
  ⟨lay.base.table.high,lay.base.buffers.work.high,lay.space.high,lay.scratch.high,
    lay.dest.high,lay.base.workSep,lay.base.destSep,lay.base.buffers.sep,
    lay.keyStop,lay.idStop,lay.tabStop,lay.keyOut,lay.idOut,lay.tabOut,lay.stopOut⟩

/-- A polynomial in key bits, ID bits and pointer bits times the row count
plus one. Here A includes code pointers and effective addresses. -/
def timeBound (u b A : ℕ) :=
  let width := b+2*(if u = 0 then 0 else u.log2+1)+A+4
  (1+3*A+width*width) * (65*(b+1)*(u+1))

theorem time_le (hi u b L : ℕ) :
    (meter hi u b).unit L * ticks u b ≤ timeBound u b (max hi L).size := by
  refine Nat.mul_le_mul ?_ (ticks_le u b)
  change 1 + 3*(max hi L).size + (StableLast.wordBits u b + (max hi L).size + 2 + 1)^2 ≤ _
  unfold StableLast.wordBits
  rw [pow_two]
  exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _

/-- A local price valid even when the caller has chosen an oversized envelope.
The code endpoint and data endpoints are computed from the actual placement. -/
theorem groupOrder_priced (lay : Layout w src dst tab stop out u b) (bound : ∀ i, f i < 2^b)
    (input : Input s.mem src dst tab stop out b f) (live : s.halted = false)
    (atPC : At P s.pc (fragment ctl (lowered groupOrder) s.pc)) :
    let hi := top src dst tab stop out u
    ∃ z k, Groups.Returned (meter hi u b) (s.pc+172) P s groupOrder (ticks u b)
      (writes dst tab stop out u (lastIDs f).length) (Result src dst tab stop out b f) z k ∧
      Preserved P s src out f k ∧
      z.time ≤ s.time + timeBound u b (max hi (s.pc+172)).size := by
  obtain ⟨z,k,r,pre⟩ := groupOrder_placed (lay.regions.layout b) bound input live atPC
    (L := s.pc+172) (by rw [groupOrder_size])
  exact ⟨z,k,r,pre,r.time.trans (Nat.add_le_add_left (time_le ..) _)⟩

/-- Fully placed entry without a width or window hypothesis. Only the keys
and register arguments are input data. The two buffers, price and prefix
guarantees below all refer to the same actual return. -/
theorem groupOrder_from_keys (space : Regions src dst tab stop out u) (bound : ∀ i, f i < 2^b)
    (input : Input s.mem src dst tab stop out b f) (live : s.halted = false)
    (atPC : At P s.pc (fragment ctl (lowered groupOrder) s.pc)) :
    let hi := top src dst tab stop out u
    ∃ z k, Groups.Returned (meter hi u b) (s.pc+172) P s groupOrder (ticks u b)
      (writes dst tab stop out u (lastIDs f).length) (Result src dst tab stop out b f) z k ∧
      Preserved P s src out f k ∧
      z.time ≤ s.time + timeBound u b (max hi (s.pc+172)).size ∧
      z.mem 22 = ((lastIDs f).length : ℤ) ∧
      WordsAt z.mem dst (Radix.encode (Radix.passes f (List.finRange u) b)) ∧
      WordsAt z.mem out (encodePairs (descriptors f)) := by
  obtain ⟨z,k,r,pre,cost⟩ := groupOrder_priced (space.layout b) bound input live atPC
  exact ⟨z,k,r,pre,cost,r.value.words⟩

#print axioms top
#print axioms meter
#print axioms timeBound
#print axioms groupOrder_placed
#print axioms groupOrder_priced
#print axioms groupOrder_from_keys

end CVPRelease.GroupOrder
