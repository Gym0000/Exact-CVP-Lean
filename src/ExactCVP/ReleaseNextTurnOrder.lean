import ExactCVP.ReleaseNextTurnAccess

/-! # The next item and the ordered residual list

The interpretation functions can return pairs themselves, rational values,
or entire action laws. They need no injectivity or nonzero-output premise.
-/

namespace CVPRelease.NextTurn

open LinftySVP.Algorithm (Memory Program State bits addressBits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open scoped RSA.Machine.Primitives
open TurnTable (Request)
open Edge (Log)
open GridRAM (PairAt)
open FlagImage (Local)
open TurnTable (requests encode pair read readAt interpret count fallback trial)
open GridRAM (pack)

variable {m v : Memory} {X Y N f d F n L k : ℕ} {xs ys : List Grid.Width}
  {rs skip rest : List Request} {r : Request} {P : Program} {s t : State} {e : Exits}
  {α : Type*}

def Action.view (D : Grid.Width → α) (H : Grid.Width → Grid.Width → α) (z : α) :
    Action → Option α
  | .done => none
  | .pick .. => some z
  | .direct _ q => some (D q)
  | .hot _ _ u q _ => some (H u q)

def ordered (xs ys : List Grid.Width) (N : ℕ) (D : Grid.Width → α)
    (H : Grid.Width → Grid.Width → α) (z : α) :=
  xs.map D ++ z :: xs.flatMap fun u => ys.flatMap fun q => List.replicate N (H u q)

variable (D : Grid.Width → α) (H : Grid.Width → Grid.Width → α) (z : α)

theorem view_resolve (m : ℕ → ℤ) (r : Request) :
    (resolve m r).view D H z = some (interpret m D H z r) := by
  unfold resolve TurnTable.interpret
  split_ifs <;> rfl

theorem Table.head_view (h : Table m X xs Y ys N d rs) :
    (current m rs).view D H z = (TurnTable.decode m D H z).head? := by
  rw [TurnTable.decode,h.read_eq]
  cases rs with
  | nil => rfl
  | cons r rs => exact view_resolve D H z m r

theorem interpreted_same (cold : Rows m X xs) (hot : Rows m Y ys)
    (fr : ∀ i, 257 ≤ i → v i = m i) (o : Origin X xs.length Y ys.length N r) :
    interpret v D H z r = interpret m D H z r := by
  cases o with
  | pick => rfl
  | direct i hi =>
    have row := cold i hi
    simp [TurnTable.interpret,TurnTable.direct,row.pair_eq,(row.keep fr).pair_eq]
  | hot i j hi hj copies =>
    have a := cold i hi
    have b := hot j hj
    simp [TurnTable.interpret,TurnTable.trial,a.pair_eq,b.pair_eq,
      (a.keep fr).pair_eq,(b.keep fr).pair_eq]

theorem Table.tail_view (h : Table s.mem X xs Y ys N d rs)
    (path : Result P e s t d rs.length (current s.mem rs)) :
    TurnTable.decode t.mem D H z = (TurnTable.decode s.mem D H z).tail := by
  have post := h.after path
  rw [TurnTable.decode,TurnTable.decode,post.read_eq,h.read_eq,← List.map_tail]
  apply List.map_congr_left
  intro r hr
  exact interpreted_same D H z h.cold h.hot path.preserved.high (post.valid r hr)

/-- The suffix laws use the actual resident rows even when the caller
has advanced the frontier since materialization. -/
theorem order_live (out : TurnTable.Result X xs.length Y ys.length N f m) (hf : 258 ≤ f)
    (cold : Rows m X xs) (hot : Rows m Y ys)
    (eq : requests X xs.length Y ys.length N = skip ++ rest)
    (same : ∀ i, 257 ≤ i → v i = m i) (args : ∀ i, 115 ≤ i → i ≤ 132 → v i = m i)
    (base : v 150 = ((f+3*skip.length:ℕ):ℤ)) (left : v 151 = (rest.length:ℤ)) :
    Table v X xs Y ys N (f+3*skip.length) rest ∧
    TurnTable.decode v D H z = (ordered xs ys N D H z).drop skip.length ∧
    (current v rest).view D H z = (ordered xs ys N D H z)[skip.length]? := by
  have tab := (of_result out hf cold hot).suffix eq args same base left
  have order : ordered xs ys N D H z = TurnTable.decode m D H z :=
    (out.decode_eq cold.data hot.data D H z).symm
  have suff : TurnTable.decode v D H z = (ordered xs ys N D H z).drop skip.length := by
    rw [order,TurnTable.decode,TurnTable.decode,tab.read_eq,out.read_eq,eq,← List.map_drop,
      List.drop_left]
    apply List.map_congr_left
    exact fun r hr => interpreted_same D H z cold hot same (tab.valid r hr)
  exact ⟨tab,suff,(tab.head_view D H z).trans (by rw [suff,List.head?_drop])⟩

/-- Identification by position. In particular two copies of a hot
trial occupy two slots even if the interpreted value is zero. -/
theorem order_suffix (out : TurnTable.Result X xs.length Y ys.length N f m) (hf : 258 ≤ f)
    (cold : Rows m X xs) (hot : Rows m Y ys)
    (eq : requests X xs.length Y ys.length N = skip ++ rest) :
    let a := atSuffix m f skip rest
    TurnTable.decode a D H z = (ordered xs ys N D H z).drop skip.length ∧
    (current a rest).view D H z = (ordered xs ys N D H z)[skip.length]? := by
  intro a
  have high (i : ℕ) (hi : 257 ≤ i) : a i = m i := by
    simp [a,atSuffix,Finsupp.update_apply,show i ≠ 150 by omega,show i ≠ 151 by omega]
  have args (i : ℕ) (lo : 115 ≤ i) (hi : i ≤ 132) : a i = m i := by
    simp [a,atSuffix,Finsupp.update_apply,show i ≠ 150 by omega,show i ≠ 151 by omega]
  exact (order_live D H z out hf cold hot eq high args
    (by simp [a,atSuffix,Finsupp.update_apply]) (by simp [a,atSuffix])).2

#print axioms Action.view
#print axioms ordered
#print axioms Table.tail_view
#print axioms order_suffix
#print axioms order_live

end CVPRelease.NextTurn
