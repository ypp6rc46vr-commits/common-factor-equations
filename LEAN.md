# Formal verification scope

This archive checks parts of Sections 3 and 4 of the [preprint](papers/common-factors/en/main.pdf). It does **not** formalize either main theorem in full. See [Audit.lean](lean/Audit.lean) and the [printed signatures](audit.log) for the hypotheses and axiom dependencies.

## Columns and prefixes

- [Column119.column_lower and Column119.column_true](lean/Check119/Test.lean) concern the specified matrix of shifts modulo a nonzero polynomial over a field. Nonvanishing forces the prefix degree bounds. Taking all the true indices gives nonvanishing. The prefix bounds alone are not claimed to be sufficient.
- The column definitions and determinant conventions are in [ColumnDef](lean/Check119/ColumnDef.lean) and [Det](lean/Check119/Det.lean).

## Root data and selection

The input [system](lean/Check119/LocalOrders.lean) supplies distinct roots and positive multiplicities. The formal model can mark a representative root in each positive-score block.

- [Column119.System.selection](lean/Check119/Selection.lean) separates the vanishing case from the case with a unique least-weight surviving candidate.
- [Column119.System.test_iff](lean/Check119/Sums.lean) relates simultaneous vanishing of the grouped sums in this model to the threshold on the degree of the common divisor.
- [Rep126.unique, Rep126.trim and Rep126.ordered](lean/Check119/Rep126.lean) check that each positive-score block in a least surviving candidate contains a single distinct root, that retaining all such candidates suffices for the test, and that one may restrict to least-index representatives. The zero-score remainder can contain several roots. Higher-weight sums in a marked model need not equal the corresponding unmarked sums.

## What remains on paper

Passing from coefficients to the supplied root data, comparing with the unordered construction, and descending to integer coefficient equations use the written proof. The lower bounds, the optimal equation counts, separate homogeneity, scalar sampling bounds, collision examples and appendix are not certified by these declarations.

Only the local modules in the archive were built from scratch. External packages and their compiled dependencies were reused at the revisions in [lake-manifest.json](lean/lake-manifest.json). The audit checks the named declarations, not every statement in the article.
