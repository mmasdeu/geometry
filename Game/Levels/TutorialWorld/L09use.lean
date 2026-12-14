import Game.Metadata
import Game.Levels.TutorialWorld.L08have
open IncidencePlane --hide


World "TutorialWorld"
Level 9

Title "The use tactic"
TheoremTab "∈"

Introduction
"
Later on we'll need to prove that something *exists*.
The goal will look like `⊢ ∃ x, P x`, where `∃` reads *there exists* and
`P x` means *x satisfies property P*. So the goal says 'there is an x with property P'.
That's where `use` comes in. If you know that an object `a` satisfies `P`, then `use a`
turns the goal into `⊢ P a`.

In this example, we need a line through two given points $P$ and $Q$. The function
`line_through P Q` supplies a line through both points; `line_through_left` and
`line_through_right` are the axioms that guarantee this.
Type `use line_through P Q`. Then use `constructor` to split the two membership goals,
and finish with tactics you already know.
"

variable {Ω : Type} [IncidencePlane Ω] --hide

/--
Find a line that contains the point $P$.
-/
Statement (P Q : Ω) :
∃ ℓ : Line Ω, P ∈ ℓ ∧ Q ∈ ℓ := by
  use line_through P Q
  constructor
  · apply line_through_left
  · apply line_through_right

NewTactic use
