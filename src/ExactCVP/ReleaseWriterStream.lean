import ExactCVP.ReleaseWriterRuns

/-!
# Composing calls on a stream

A caller can either accumulate a tagged prefix (including any status bit)
or supply code for the remaining fields. The latter code is free to change
register 200 when loading its next value. No list pointer or counter is
assigned to any of the caller's registers here.
-/

namespace CVPRelease.Writer

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured LinftySVP.Layered.Main
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVPBase.Encoding Pilot.B

variable {w : Window} {m u : Memory} {z : ℤ} {p q k j : ℕ} {xs ys : List Bool}
  {tail : Text} {E : Finset ℕ} {post : Memory → Prop}

/-- The return convention at any boundary between fields. -/
structure Emitted (p : ℕ) (xs : List Bool) (u : Memory) : Prop where
  tagged : Tagged u p xs
  cursor : u 201 = ((p + xs.length : ℕ) : ℤ)

theorem emitted_nil (cur : m 201 = (p : ℤ)) : Emitted p [] m :=
  ⟨tagged_nil m p, cur⟩

theorem emitted_append (h : Tagged u p xs) (t : Emitted (p+xs.length) ys u) :
    Emitted p (xs ++ ys) u := by
  refine ⟨tagged_append h t.tagged, ?_⟩
  rw [t.cursor, List.length_append, Nat.add_assoc]

/-- A writer can overwrite arbitrary old data starting at the cursor.
Everything between the beginning of the stream and the cursor survives. -/
theorem append_result (lo : 257 < p) (prior : Tagged m p xs)
    (fr : SameOutside (writes (p+xs.length) (Signed.ofInt z).wire.length) m u)
    (out : Result m z (p+xs.length) u) :
    Emitted p (xs ++ (Signed.ofInt z).wire) u := by
  apply emitted_append _ ⟨out.tagged, out.cursor⟩
  apply tagged_congr prior
  intro a lower upper
  exact fr _ (by rw [mem_writes]; omega)

/-- Forward iteration. The previous output may include arbitrary leading
bits followed by any list of fields, such as a prefix of `Spec.rows A`. -/
theorem writer_append {lead : List Bool} {done : List ℤ}
    (input : m 200 = z) (prior : Emitted p (lead ++ encode done) m) (lo : 257 < p)
    (position : q = p + (lead ++ encode done).length)
    (capacity : q + 2*k + 2 ≤ w.hi) (bound : bits z ≤ k)
    (word : bits z ≤ (w.env 0).width) :
    Runs w writer m (ticks k) (writes q (Signed.ofInt z).wire.length)
      (fun u => Result m z q u ∧ Emitted p (lead ++ encode (done ++ [z])) u) := by
  subst q
  apply (writer_runs input prior.cursor (by omega) capacity bound word).result
  intro u fr out
  refine ⟨out, ?_⟩
  have snoc : encode (done ++ [z]) = encode done ++ (Signed.ofInt z).wire := by
    rw [encode, List.map_append, pack_append, List.map_singleton, pack_cons, pack_nil,
      List.append_nil]
    rfl
  rw [snoc, ← List.append_assoc]
  exact append_result lo prior.tagged fr out

/-- General continuation rule in the library judgment. The continuation
gets both the register results and the entire caller frame. -/
theorem writer_then
    (input : m 200 = z) (cursor : m 201 = (q : ℤ)) (lo : 257 < q)
    (capacity : q + 2*k + 2 ≤ w.hi) (bound : bits z ≤ k)
    (word : bits z ≤ (w.env 0).width)
    (next : ∀ u, SameOutside (writes q (Signed.ofInt z).wire.length) m u →
      Result m z q u → Runs w tail u j E post) :
    Runs w (.seq writer tail) m (ticks k + j)
      (writes q (Signed.ofInt z).wire.length ∪ E) post :=
  (writer_runs input cursor lo capacity bound word).seq next

/-- Backward composition for an arbitrary remainder of the row-major list.
Only the completed field must be protected from writes by the continuation.
The continuation supplies its own actual code, bounds and postcondition. -/
theorem writer_cons {zs : List ℤ}
    (input : m 200 = z) (cursor : m 201 = (q : ℤ)) (lo : 257 < q)
    (capacity : q + 2*k + 2 ≤ w.hi) (bound : bits z ≤ k)
    (word : bits z ≤ (w.env 0).width)
    (protect : Disjoint E (rg q (Signed.ofInt z).wire.length))
    (next : ∀ u, SameOutside (writes q (Signed.ofInt z).wire.length) m u →
      Result m z q u → Runs w tail u j E
        (fun v => Emitted (q + (Signed.ofInt z).wire.length) (encode zs) v ∧ post v)) :
    Runs w (.seq writer tail) m (ticks k + j)
      (writes q (Signed.ofInt z).wire.length ∪ E)
      (fun v => Emitted q (encode (z :: zs)) v ∧ post v) := by
  apply writer_then input cursor lo capacity bound word
  intro u fr out
  apply (next u fr out).result
  rintro v saved ⟨rest, ok⟩
  refine ⟨?_, ok⟩
  change Emitted q ((Signed.ofInt z).wire ++ encode zs) v
  apply emitted_append _ rest
  apply tagged_congr out.tagged
  intro a start stop
  exact saved a (fun ha => Finset.disjoint_left.mp protect ha (mem_rg.mpr ⟨start, stop⟩))

/-- The ordinary write set of the next field always protects this one,
without a gap or an extra allocation between fields. -/
theorem next_disjoint (lo : 257 < q) (a b : ℕ) :
    Disjoint (writes (q+a) b) (rg q a) := by
  apply Finset.disjoint_left.mpr
  intro i hi hit
  rw [mem_writes] at hi
  rw [mem_rg] at hit
  omega

end CVPRelease.Writer

#print axioms CVPRelease.Writer.writer_append
#print axioms CVPRelease.Writer.writer_then
#print axioms CVPRelease.Writer.writer_cons
