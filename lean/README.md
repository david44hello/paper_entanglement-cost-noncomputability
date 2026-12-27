<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

**Partial formalization.** Of ten checked statements, six establish supporting results or examples and four also contain deductions that assume steps of this paper's own proof. Lean leaves the quantum constructions, the effective encodings and the full noncomputability and minimax arguments open.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean’s kernel checked the proofs | passed |
| nanoda | An independent proof checker checked the exported proofs | passed |
| Comparator | The ten proved statements match their Lean specifications | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_entanglement-cost-noncomputability/

<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Quantum Entanglement Cost and One-Way Distillation Rates Are Noncomputable

[Paper](../paper/entanglement_cost_noncomputability_v1.pdf) · [Source](../paper/entanglement_cost_noncomputability.tex) · [Formal statements](comparator/Challenge.lean) · [Definitions](EntanglementCostNoncomputability/Definitions.lean) · [Proof map](PROOF_MAP.md)

Theorems 1.1–1.4, Corollary 1.5 and Theorem 1.6 remain incomplete in Lean as stated. In particular, the proof for Theorem 1.6 recovers entanglement cost as a supremum given a sufficiently accurate estimator and model assumptions. The argument excluding computable estimators with error below 1/2 remains in the paper. Theorem 7.4 also requires an effective enumeration and an oracle algorithm.

## Six supporting statements

The identifiers below match the [list of declarations](CLAIM_MAP.tsv). Each statement is proved in its stated setting. Applying an abstract estimate to a particular quantum channel can require further work.

| Statement | What Lean proves |
| --- | --- |
| `nv` | Examples satisfying the five sets of assumptions and two parameter identities. The example for halting uses a Boolean flag. |
| `t01` | Rational positive semidefinite factorization, Stinespring and purification matrix identities, and rationality under Clifford conjugation in Lemmas 2.1–2.2. Bit-size bounds are omitted. |
| `t02` | Convergence, total variation bounds and rational grids in Lemma 3.1 for abstract word entropies satisfying the nonnegativity, subadditivity, permutation and Hamming bounds in `SubadditiveWordEntropy`. The channel instance remains open. |
| `t05` | The phase cancellation and parameter algebra of Section 5. The final scalar deductions use the inequalities in (5.13) and (5.15) as premises. They leave the channel construction and entropy estimates open. |
| `t06` | The matrix square-root inequality, perturbation estimates and scalar entropy bounds in Section 7. The effective optimization over quantum measurements remains open. |
| `t07` | Numerical threshold, amplification and finite-cutoff estimates from Section 6. These do not construct the states of Corollary 1.5. |

## Four statements with additional model assumptions

- **`t03`** proves Pauli matrix identities, flat marginals, projection preservation and noise estimates. For Proposition 3.2, `PullbackEntropyModel` supplies a lower bound for every ensemble and an ensemble attaining the bound. Lean derives the block identity and limit in the model.
- **`t04`** proves steering matrix identities, the binomial expectation and positivity after mixing. For Theorem 1.3, `SharingReductionModel` supplies steering and entropy bounds, the rate inequalities and the effect of depolarization. Lean derives (1.12)–(1.14), with the relevant limits assumed for (1.13).
- **`t08`** proves scalar exponential, product and fidelity estimates and the error bound for the constant guess 1/2. Given the fidelity bounds, tensor-power law, strong converse and achievability in `DilutionFidelityModel`, an estimator with error below 1/2 yields a rational-rate test and the supremum formula. The proof does not establish the strong converse for the physical states.
- **`t09`** proves a bisection bound, a tolerance estimate and a separate result on recursive enumerability using Mathlib’s halting problem. Given `HeadlineReductionPackage`, it also proves threshold tests for entanglement cost and for the four one-way rates on the promised class, along with cutoff bounds. The model assumes the halting and nonhalting estimates, grid approximation, rate laws and sharing construction, including the promise and dimension bounds. The tests use given approximations and power choices satisfying the stated error budgets. The abstract machines and states have no effective encoding in these proofs.

The model assumptions are theorem parameters. The ten proofs use no custom axioms. Their axiom dependencies are contained in Lean’s three standard axioms. The comparison file holds the statements as placeholders. [Solution.lean](comparator/Solution.lean) imports the proved declarations.

## Reproducing the checks

From this directory, with Lean 4.35.0 and Mathlib 4.35.0, run the following commands. The [verification guide](VERIFICATION_GUIDE.md) explains each check.

```bash
sha256sum -c FROZEN_STATEMENTS_SHA256SUMS
lake build --no-cache EntanglementCostNoncomputability
lake env lean PrintAxioms.lean
lake --no-cache comparator --config=comparator.json
```
