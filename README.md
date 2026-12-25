# A nonpolytopal Bier sphere from two affine planes

Caius Folkerts · December 2026

[The main theorem](SmallBier.lean) proves that a specific Bier sphere has
**36 vertices**, dimension **16**, and no convex realization. In fact, no
placement of the vertices in real affine 17-space admits a supporting
hyperplane for each prescribed nonempty face, even if extra faces are allowed.

## The construction

Take two disjoint copies $X$ and $Y$ of the affine plane over $\mathbb F_3$.
A four-set has type 1 if it contains a line and type 0 otherwise.
The [complex $K$](SmallBier/Planes.lean) contains all sets of size less than
nine and none of size greater than nine. For a nine-set $A$ the rule is

| Number of points in $A \cap X$ | When $A$ belongs to $K$ |
| --- | --- |
| 0 to 3 | Never |
| 4 | $A \cap X$ and $Y \setminus A$ have different types |
| 5 | $X \setminus A$ and $A \cap Y$ have the same type |
| 6 to 9 | Always |

The [Bier sphere](SmallBier/Example.lean) is the deleted join of $K$ and its
Alexander dual. Every singleton in both copies is a face. The maximum face
size is 17. The general Bier sphere theorem identifies this complex as a
sphere. The Lean proof works directly with its faces and does not require
a topological classification.

## Proof

The proof starts with an isomorphism from the nonempty face poset to the
nonempty proper exposed faces of a polytope. [Bridge](SmallBier/Bridge.lean)
recovers the vertex incidences and [Realization](SmallBier/Realization.lean)
passes to homogeneous coordinates.

For each choice of one vertex over each label, form a determinant. Varying
four labels gives a strict inequality between products of these determinants.
The [matrix inequality](SmallBier/Matrix.lean) and the
[sign argument](SmallBier/Signs.lean) imply the [four-label test](SmallBier/Test.lean).
The proof handles vanishing determinants [directly](SmallBier/Log.lean).
[Averaging](SmallBier/Average.lean) over the two plane automorphism groups
forces a real number and its negative to be strictly negative.

## Verification

With Elan and Git installed, run

```sh
lake exe cache get
lake --wfail build
lake env lean Audit.lean
lake env lean Verify.lean
```

The toolchain and Mathlib are pinned to Lean 4.36.0.
[Verify.lean](Verify.lean) proves the solved variant in
[Formal Conjectures PR #11880](https://github.com/google-deepmind/formal-conjectures/pull/11880)
by relabelling the two planes as `Fin 18`.
Both axiom checks require the dependencies to be exactly `propext`,
`Classical.choice`, and `Quot.sound`.

## References

- A. Björner, A. Paffenholz, J. Sjöstrand and G. M. Ziegler,
  [Bier spheres and posets](https://arxiv.org/abs/math/0311356), 2005.
- C. Folkerts, [Explicit nonpolytopal Bier spheres](https://doi.org/10.5281/zenodo.24166384),
  November 2026. This earlier construction uses sign rank.
- A. Ferents and I. Limonchenko,
  [An explicit example of a nonpolytopal Bier sphere](https://arxiv.org/abs/2612.02875),
  Problem 2.8. The minimum dimension and minimum number of vertices remain open.

The Lean formalization was developed with OpenAI Codex.
