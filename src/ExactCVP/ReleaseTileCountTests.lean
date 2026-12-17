import ExactCVP.ReleaseTileCountGate

/-!
# Boundary runs on the combined program

The small cases quantify over arbitrary initial scratch, control, output
and unrelated data. The two placement tests use complete input memories.
-/

namespace CVPRelease.TileCount

open CVP.BlockSearch BudgetGate
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace Tests

def request (n u v pairs : ℕ) : Request := ⟨⟨2,100000⟩, n, u, v, pairs⟩

/-- Use 17-bit fields, output at the first heap cell and input just above it. -/
def Case (d : Request) (xs : Rows) (t : ℕ) (bit : ℤ) : Prop :=
  ∀ m : Memory, d.AtInput m → m 206 = 257 → m 207 = 258 → m 208 = (xs.length : ℤ) →
    WordsAt m 258 (encodeRows xs) →
    Runs (localWindow d.n (countBits 17) (258 + 2*xs.length)) program m
      (ticks d.n + 1 + fuel d.n xs.length) (writes ∪ footprint 257)
      (fun u => u 210 = 1 ∧ u 211 = bit ∧ u 257 = (t : ℤ) ∧
        d.Result t u ∧ WordsAt u 258 (encodeRows xs))

private theorem check {d : Request} {xs : Rows} {t : ℕ} {bit : ℤ}
    (fit : d.Fits 17) (fields : Fields 17 xs) (pass : d.pass = true)
    (value : total d.n d.v xs = t) (decision : ((d.answer t).toNat : ℤ) = bit) :
    Case d xs t bit := by
  intro m i ptr start len data
  let w := localWindow d.n (countBits 17) (258 + 2*xs.length)
  have room : Room w d.n (countBits 17) :=
    ⟨by change 256 < 258 + 2*xs.length; omega, le_rfl⟩
  have stream : Stream w 17 m 257 258 xs :=
    ⟨Source.above fields (by decide) le_rfl, by decide, by change 257 < 258 + 2*xs.length; omega,
      ptr, start, len, data⟩
  have h := taken_run room fit i pass stream
  rw [value] at h
  apply h.result
  rintro u fr ⟨out, count⟩
  refine ⟨by simp [out.bit, pass], out.accepted.trans decision, count.word, out, ?_⟩
  apply wordsAt_frame data fr
  rw [encode_length]
  apply Finset.disjoint_left.mpr
  intro a ha hb
  rw [Finset.mem_union, mem_writes, mem_footprint] at ha
  rw [mem_rg] at hb
  omega

theorem empty : Case (request 0 0 0 0) [] 0 1 := by
  apply check
  · constructor <;> decide
  · constructor <;> simp
  all_goals decide

/-- The first product is larger than a field despite the final zero. -/
theorem zero_depth : Case (request 9 1 0 0) [(131071,131071)] 0 1 := by
  apply check
  · constructor <;> decide
  · constructor <;> simp
  all_goals decide

/-- T is four. This exercises a partial last block on each axis,
exact multiples, zero rows, and a group strictly smaller than T. -/
theorem clipped :
    Case (request 20 10 5 17) [(5,3),(4,8),(0,666),(9,9),(2,0),(1,2)] 28 1 := by
  apply check
  · constructor <;> decide
  · constructor <;> simp
  all_goals decide

/-- Three identical groups must be counted with their multiplicity. -/
theorem repeated : Case (request 10 2 3 0) [(3,3),(3,3),(3,3)] 24 1 := by
  apply check
  · constructor <;> decide
  · constructor <;> simp
  all_goals decide

/-- At side one, a total of exactly 512 is accepted. -/
theorem at_limit : Case (request 0 1 1 0) [(2,255)] 510 1 := by
  apply check
  · constructor <;> decide
  · constructor <;> simp
  all_goals decide

theorem past_limit : Case (request 0 1 1 0) [(7,73)] 511 0 := by
  apply check
  · constructor <;> decide
  · constructor <;> simp
  all_goals decide

/-- The sum exceeds the field budget and is stored intact on second rejection. -/
theorem wide_count : Case (request 10 1 2 0) [(1024,1024),(1024,1024)] 524288 0 := by
  apply check
  · constructor <;> decide
  · constructor <;> simp
  all_goals decide

#print axioms empty
#print axioms zero_depth
#print axioms clipped
#print axioms repeated
#print axioms at_limit
#print axioms past_limit
#print axioms wide_count

end Tests
end CVPRelease.TileCount
