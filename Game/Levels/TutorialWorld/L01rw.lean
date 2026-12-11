import Game.Metadata
open IncidencePlane --hide


World "TutorialWorld"
Level 2

Title "The `rw` (rewrite) tactic"
TheoremTab "∈"
Introduction "
Next up is `rw`, which stands for rewrite.

If you know that `A = B`, then anything involving `A` can be replaced with `B` instead.

For example, if `h : A = B` is in your local context, then `rw [h]` replaces every `A` in the goal with `B`.

Look at the local context: `A`, `B` and `C` are points of the plane `Ω`. We want to prove that if `A = B`
and `B = C`, then `A = C`.

Try applying the rewrite rules one at a time. Enter a tactic and click Execute in (the default) Typewriter mode. 

In Lean4, the `rw` tactic automatically closes a goal if the rewrite results in a trivial identity like `C = C`. 
"

open Set IncidencePlane

variable {Ω : Type} [IncidencePlane Ω]

/--
If A, B and C are points with A = B and B = C, then A = C.
-/
Statement (A B C: Ω) (h1 : A = B) (h2 : B = C) : A = C := by
  rw [h1]
  assumption


Conclusion
"
# Exploring your proof

If you're in 'Raw code' mode , click on the beginning of the line `rw` and move your cursor left and right with the arrow keys.
Notice how the goal changes. You can inspect Lean's state (hypotheses and goal) at every line of your proof. Can you spot exactly where the goal changes?

There are at least two ways to prove the goal. Can you prove the goal using the `assumption` tactic? How about without the `assumption` tactic?
"

NewTactic rw
