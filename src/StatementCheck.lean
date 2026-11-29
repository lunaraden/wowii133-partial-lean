import C133Week8

/-!
# Statement check

Each theorem below has as its type the type of the repository's own
`WrittenOnTheWallII.GraphConjecture133.conjecture133 G h`, read off with `type_of%`,
and is proved by one of this repository's theorems plus its extra hypothesis.
So Lean, not a text comparison, checks that each result states the repository's
conjecture under the named extra hypothesis. `type_of%` only reads the type; the
proofs do not use the `sorry` in `conjecture133`, which `#print axioms` confirms.
-/

open SimpleGraph

namespace StatementCheck

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- Every connected graph with a 4-cycle (not necessarily induced) satisfies the statement,
so the open cases are all $C_4$-free. -/
theorem of_hasC4 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hC4 : ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) :
    type_of% (WrittenOnTheWallII.GraphConjecture133.conjecture133 G h) :=
  LeanHuntSmall.stmt_of_C4free G h (fun hfree => (hfree hC4).elim)

theorem of_l_le_rad_sub_one (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hl : l G ≤ (G.radius.toNat : ℝ) - 1) :
    type_of% (WrittenOnTheWallII.GraphConjecture133.conjecture133 G h) :=
  LeanHuntESS133.conjecture133_of_l_le_rad_sub_one G h hl

theorem of_radius_one (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hr : G.radius.toNat = 1) :
    type_of% (WrittenOnTheWallII.GraphConjecture133.conjecture133 G h) :=
  LeanHuntSmall.conjecture133_of_radius_one G h hr

theorem of_l_le_two (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hl : l G ≤ 2) :
    type_of% (WrittenOnTheWallII.GraphConjecture133.conjecture133 G h) :=
  LeanHuntSmall.conjecture133_of_l_le_two G h hl

theorem of_l_le_three (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hl : l G ≤ 3) :
    type_of% (WrittenOnTheWallII.GraphConjecture133.conjecture133 G h) :=
  LeanHuntSmall.conjecture133_of_l_le_three G h hl

theorem of_radius_two_l_le_seven (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hr : G.radius.toNat = 2) (hl : l G ≤ 7) :
    type_of% (WrittenOnTheWallII.GraphConjecture133.conjecture133 G h) :=
  LeanHuntSmall.conjecture133_of_radius_two_l_le_seven G h hr hl

theorem of_known_s6 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hs : G.radius.toNat = 1 ∨ l G ≤ 3 ∨ (G.radius.toNat = 2 ∧ l G ≤ 7) ∨
      l G ≤ (G.radius.toNat : ℝ) - 1) :
    type_of% (WrittenOnTheWallII.GraphConjecture133.conjecture133 G h) :=
  LeanHuntSmall.conjecture133_of_known_s6 G h hs

end StatementCheck

#print axioms StatementCheck.of_hasC4
#print axioms StatementCheck.of_l_le_rad_sub_one
#print axioms StatementCheck.of_radius_one
#print axioms StatementCheck.of_l_le_two
#print axioms StatementCheck.of_l_le_three
#print axioms StatementCheck.of_radius_two_l_le_seven
#print axioms StatementCheck.of_known_s6
